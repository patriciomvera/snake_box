import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s25512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126454307012636) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879316) (lf 7010528447911373914144) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1974497)) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (node (lf 4094074917) (lf 8412724223781565628506) (lf 4094074917) (lf 4094074917)) (node (lf 6510338135) (lf 8781587032269226901566) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 32437673631771) (lf 8633995059783214399540) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015844192430) (lf 7674701293364533772296) (lf 105015844192430) (lf 105015844192430)) (lf 1108016365720617126) (lf 3449251)) (node (node (lf 725166411895472272) (lf 126456320278586) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 100344827939109294114947084) (lf 8191246158425383026700) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1080995317645164718) (lf 8043555118842196099096))) (node (node (node (lf 1122313) (lf 8265123215508996046876) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 8412724216084984234060) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 999890383049900068) (lf 119311441649815) (lf 119311441649815)) (lf 3260687)) (node (node (lf 46731190542357) (lf 8486457131592242069548) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 8634112179761805312100) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401457348640) (lf 3342667)) (node (node (lf 18143888187405) (lf 8412697181293080428596) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778626117) (lf 666609713080860684) (lf 6778626117) (lf 6778626117)) (lf 991345) (lf 3539327)) (node (node (lf 88253503491431971867082756) (lf 8634103149472806371386) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6375989323) (lf 8781587009179482718228) (lf 6375989323) (lf 6375989323)) (lf 958515) (lf 119856968712216))) (node (node (node (lf 80999653353768227677749252) (lf 100066832859176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 8855401042256591503444) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454570708) (lf 8191210143922015158310) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211553)) (node (node (lf 84023517546408279848181766) (lf 8634103141776224976940) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120508441) (lf 936857581996605510) (lf 8120508441) (lf 8120508441)) (lf 15504023779) (lf 3440987)) (node (node (lf 2214846487) (lf 112162400469046) (lf 2214846487) (lf 2214846487)) (node (lf 126458200178887) (lf 7453160222693544607756) (lf 126458200178887) (lf 126458200178887)) (lf 129207784521898) (lf 14630469643)) (node (node (lf 3288670247) (lf 136353133035596) (lf 3288670247) (lf 3288670247)) (node (lf 6510223439) (lf 6494019608349008805910) (lf 6510223439) (lf 6510223439)) (lf 958565) (lf 8412697165899917639704))) (node (node (node (lf 1302673) (lf 8486529186987256873000) (lf 1302673) (lf 1302673)) (node (lf 132503030800529) (lf 8634112170965712289876) (lf 132503030800529) (lf 132503030800529)) (node (lf 122060489179290) (lf 972891880533131312) (lf 122060489179290) (lf 122060489179290)) (lf 3244331)) (node (node (lf 1677893641) (lf 8633913994989921583156) (lf 1677893641) (lf 1677893641)) (node (lf 104466155454618) (lf 8191029983444245594120) (lf 104466155454618) (lf 104466155454618)) (lf 1892455) (lf 3359083)) (node (node (lf 14966841503) (lf 8412670160794827784246) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 8191102043237306908684) (lf 120410416455883) (lf 120410416455883)) (lf 7584210991) (lf 1053962166686400523)) (node (node (lf 96768366002312) (lf 123159932829786) (lf 96768366002312) (lf 96768366002312)) (node (lf 1080987069898670224) (lf 8781650060673777647638) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16577650871) (lf 7822230220953321111580)))) (node (node (node (node (lf 286731) (lf 7822338307344378200092) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 136355548954736) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 7231979448788838760480) (lf 119311307530389) (lf 119311307530389)) (lf 3482023)) (node (node (lf 14026940557) (lf 125355869110316) (lf 14026940557) (lf 14026940557)) (node (lf 1482930) (lf 9150621008329054142554) (lf 1482930) (lf 1482930)) (node (lf 105784551419033653416149022) (lf 972886384317087812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162431)) (node (node (lf 120407194837147) (lf 8043735278220454035508) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630405) (lf 7453367386077380771848) (lf 1630405) (lf 1630405)) (lf 843877) (lf 3391869)) (node (node (lf 1008894837821472912) (lf 9150503897146556252218) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713566560397) (lf 8781559983183671934988) (lf 112713566560397) (lf 112713566560397)) (lf 7584211025) (lf 98966247473176))) (node (node (node (lf 10201727113) (lf 8855446047466539712540) (lf 10201727113) (lf 10201727113)) (node (lf 3154468903) (lf 9150593979034708475980) (lf 3154468903) (lf 3154468903)) (node (lf 9076770979996205891734) (lf 882809985133166628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211543)) (node (node (lf 117108525703317) (lf 8043744281021662281772) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161174) (lf 9150639028225121796196) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101321433) (lf 3490125)) (node (node (lf 85837127663781805736280076) (lf 9150566944242804670516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369609413) (lf 7010429357724455305228) (lf 15369609413) (lf 15369609413)) (lf 61030076801099) (lf 11274616843)) (node (node (lf 88859811120682653817520134) (lf 9150620990736868098106) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449862223) (lf 6272586621870053474326) (lf 7449862223) (lf 7449862223)) (lf 811091) (lf 128653061865496))) (node (node (node (lf 112711552868493) (lf 116559507521576) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 8634058127770183745620) (lf 1450033) (lf 1450033)) (node (lf 1117015867454554264) (lf 972891879862042662) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3178789)) (node (node (lf 118209782210711) (lf 8855473077860397006892) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 1071978764957499486) (lf 1531963) (lf 1531963)) (lf 1892579) (lf 3318163)) (node (node (lf 4228112411) (lf 123157516910646) (lf 4228112411) (lf 4228112411)) (node (lf 663623) (lf 6272586616372495335436) (lf 663623) (lf 663623)) (lf 7315742797) (lf 15435874315)) (node (node (lf 3288670245) (lf 125358553464916) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192781) (lf 7674701301061115166742) (lf 62128917192781) (lf 62128917192781)) (lf 991351) (lf 8855464059666025971736))) (node (node (node (lf 1695903) (lf 9150666016837537234984) (lf 1695903) (lf 1695903)) (node (lf 1080961228892078224) (lf 9150639019429028773972) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6241869909) (lf 7305793463174249873470) (lf 6241869909) (lf 6241869909)) (lf 3178801)) (node (node (lf 119307280507029) (lf 117659824472116) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124085) (lf 7674566185375712411656) (lf 4094124085) (lf 4094124085)) (lf 61029808136231) (lf 3506539)) (node (node (lf 53328528777241) (lf 8486529194683838267446) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314784459) (lf 972870987395973132) (lf 129207314784459) (lf 129207314784459)) (lf 7449927727) (lf 1080989262411497483)) (node (node (lf 58827831877675) (lf 131956025983066) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 7674611231267590848538) (lf 6107603027) (lf 6107603027)) (lf 958525) (lf 100066027552796)))) (node (node (node (node (lf 2483101701) (lf 8855355975473992138780) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 8486457149184428113996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117112082825364) (lf 8191210140623480274976) (lf 117112082825364) (lf 117112082825364)) (lf 3260681)) (node (node (lf 11879587985) (lf 136350985551916) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 8634103170363527299168) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973774) (lf 8191291228506517274698) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3350935)) (node (node (lf 119857371906203) (lf 8634031088580233429044) (lf 119857371906203) (lf 119857371906203)) (node (lf 1663175) (lf 972886380290555912) (lf 1663175) (lf 1663175)) (lf 8121016361) (lf 3506557)) (node (node (lf 2886000675) (lf 8634031091878768312378) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260748) (lf 7010438369321756573716) (lf 114362968260748) (lf 114362968260748)) (lf 7583965233) (lf 9150404799263056248856))) (node (node (node (lf 106507) (lf 9150611967044938924060) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 9150611993433217990732) (lf 7449468967) (lf 7449468967)) (node (lf 136903762043093) (lf 999903577189629988) (lf 136903762043093) (lf 136903762043093)) (lf 3326231)) (node (node (lf 116558702772373) (lf 9150548925446248644652) (lf 116558702772373) (lf 116558702772373)) (node (lf 3691421721) (lf 9150666050922397696102) (lf 3691421721) (lf 3691421721)) (lf 15101272273) (lf 3473749)) (node (node (lf 86322065875085) (lf 9150593965840568942644) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 7674512144379207122956) (lf 1630279) (lf 1630279)) (lf 13355938164705535279146) (lf 11543085067)) (node (node (lf 127005875314855) (lf 116561923440716) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040730831) (lf 8191075027137100775446) (lf 16040730831) (lf 16040730831)) (lf 2023651) (lf 8412634115505134338072))) (node (node (node (lf 112161729937549) (lf 125355600674856) (lf 112161729937549) (lf 112161729937549)) (node (lf 11216124826914795094032) (lf 8486511196778003169364) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12765570287955625000986) (lf 7453340383171314171946) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162407)) (node (node (lf 117659959279767) (lf 9150666019036560490540) (lf 117659959279767) (lf 117659959279767)) (node (lf 11584834534455804051482) (lf 7453115184498247565320) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 7315693605) (lf 3440993)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (node (lf 5436383241) (lf 972862191302819852) (lf 5436383241) (lf 5436383241)) (lf 7584194605) (lf 16643981319)) (node (node (lf 3288670217) (lf 136353669906516) (lf 3288670217) (lf 3288670217)) (node (lf 132505178595533) (lf 7305793441184017317910) (lf 132505178595533) (lf 132505178595533)) (lf 7986798679) (lf 9150638986443679940632))) (node (node (node (lf 2214731789) (lf 8633886968994110799916) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 8412724221582542372950) (lf 3959873587) (lf 3959873587)) (node (lf 6510321741) (lf 8781532989073698357310) (lf 6510321741) (lf 6510321741)) (lf 3309873)) (node (node (lf 119307280490633) (lf 126455917625396) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 936823494652755976) (lf 4094074909) (lf 4094074909)) (lf 135805726941383) (lf 3342703)) (node (node (lf 10625756950164884652048) (lf 9150620988537844842550) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1053962173398221003) (lf 972874285930905612) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 132507192090799) (lf 8412417942723020161048)) (node (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (node (lf 1745107) (lf 7674701303260138422298) (lf 1745107) (lf 1745107)) (lf 1711431637323710524) (lf 8633913981795782049820)))) (node (node (node (node (lf 73735) (lf 8412670146501176623132) (lf 73735) (lf 73735)) (node (lf 96768634470540) (lf 8855401037858544992332) (lf 96768634470540) (lf 96768634470540)) (node (lf 12618104422856248672326) (lf 8781650066171335786528) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244301)) (node (node (lf 1543675923) (lf 8633995055385167888428) (lf 1543675923) (lf 1543675923)) (node (lf 7986405415) (lf 9150621011627589025888) (lf 7986405415) (lf 7986405415)) (lf 1004422578034032798) (lf 3260743)) (node (node (lf 18143888236557) (lf 8265105214304626065460) (lf 18143888236557) (lf 18143888236557)) (node (lf 1859787) (lf 8781650052977196253192) (lf 1859787) (lf 1859787)) (lf 7584129065) (lf 3408255)) (node (node (lf 55528894308389) (lf 8412724206189379584058) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465227) (lf 8781370836397368541204) (lf 5436465227) (lf 5436465227)) (lf 16174948529) (lf 9150422813661565763608))) (node (node (node (lf 1155085) (lf 9150359772062875484200) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 9150639015030982262860) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930389) (lf 972874287675736102) (lf 136904298930389) (lf 136904298930389)) (lf 3473693)) (node (node (lf 1237015) (lf 8412724198492798189612) (lf 1237015) (lf 1237015)) (node (lf 8120623129) (lf 936833392740794394) (lf 8120623129) (lf 8120623129)) (lf 1859683) (lf 3424599)) (node (node (lf 86321998758028) (lf 9150620987438333214772) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027736550504854511622) (lf 675616912335618060) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 129207851638955) (lf 12482723851)) (node (node (lf 126456052433063) (lf 125358016593996) (lf 126456052433063) (lf 126456052433063)) (node (lf 14966972615) (lf 855766396733521942) (lf 14966972615) (lf 14966972615)) (lf 1859763) (lf 8265105198911463276568))) (node (node (node (lf 385041) (lf 136350717116456) (lf 385041) (lf 385041)) (node (lf 132503030849705) (lf 8486529211176512684116) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610245001371) (lf 8781505956480817807402) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 18143619768329) (lf 9150404814656219037748) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 7231799291609604079624) (lf 105015911276699) (lf 105015911276699)) (lf 1876194) (lf 3391845)) (node (node (lf 12819095707) (lf 8412634131997808754742) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 8781370831999322030092) (lf 58829979623499) (lf 58829979623499)) (lf 1957999) (lf 1053954470104891403)) (node (node (lf 96768366002312) (lf 126458199326806) (lf 96768366002312) (lf 96768366002312)) (node (lf 1080987069898670284) (lf 8191237156723686408214) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16712130775) (lf 7822194192156302082076))) (node (node (node (lf 3288473609) (lf 102266124582956) (lf 3288473609) (lf 3288473609)) (node (lf 102266796671155) (lf 9150621006130030886998) (lf 102266796671155) (lf 102266796671155)) (node (lf 6241755165) (lf 8781541996272953114686) (lf 6241755165) (lf 6241755165)) (lf 3227961)) (node (node (lf 972861642219094152) (lf 7822338320538517733428) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341791) (lf 972868788104249352) (lf 4228341791) (lf 4228341791)) (lf 1108016365720846534) (lf 3391859)) (node (node (lf 123705863954585) (lf 117660227125306) (lf 123705863954585) (lf 123705863954585)) (node (lf 42336231399437) (lf 972881982512414732) (lf 42336231399437) (lf 42336231399437)) (lf 131407411994799) (lf 92369177608216)) (node (node (lf 128654538801323) (lf 128658162139236) (lf 128654538801323) (lf 128654538801323)) (node (lf 1744981) (lf 972885281986871322) (lf 1744981) (lf 1744981)) (lf 210014640521278) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 128653330300956) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308434414017740820) (lf 7010555469509138186272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16644964576)) (node (node (lf 9731940489) (lf 117659287601196) (lf 9731940489) (lf 9731940489)) (node (lf 4094074901) (lf 9150593986731289870426) (lf 4094074901) (lf 4094074901)) (node (lf 6510338127) (lf 999917877283504190) (lf 6510338127) (lf 6510338127)) (lf 3473723)) (node (node (lf 32437539397651) (lf 8855355988668131672116) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015844192414) (lf 972881982243979272) (lf 105015844192414) (lf 105015844192414)) (lf 9076870067985174806694) (lf 3187075)) (node (node (lf 8264866511433774596240) (lf 128655343566906) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 100344827939107644646129676) (lf 7674755338759085572108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1076488969238724782) (lf 8264916047727113371672))) (node (node (node (lf 79790579942186610048679940) (lf 8412697168098940895260) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 8486511192379956658252) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571270) (lf 118758664650788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293455)) (node (node (lf 46732801155093) (lf 8634031084182186917932) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 8855473108646722584676) (lf 135801968320663) (lf 135801968320663)) (lf 12986944728738600452128) (lf 3375437)) (node (node (lf 33537319477269) (lf 8486484157588052852788) (lf 33537319477269) (lf 33537319477269)) (node (lf 6778691653) (lf 6124985642184786214924) (lf 6778691653) (lf 6778691653)) (lf 925737) (lf 10200743943)) (node (node (lf 88255274414894044227608580) (lf 8855464078357723643962) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7449731147) (lf 999917874464931860) (lf 7449731147) (lf 7449731147)) (lf 974947) (lf 123155503644696))) (node (node (node (lf 81000834017446539126980612) (lf 9150404808059149271080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 9150548947436481200212) (lf 12819226791) (lf 12819226791)) (node (lf 1008925627905638552) (lf 8781505954281794551846) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3244321)) (node (node (lf 100615985504407) (lf 8855464070661142249516) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405152774043533336) (lf 936859781019861066) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 15772459235) (lf 3473755)) (node (node (lf 4228128799) (lf 116560447045686) (lf 4228128799) (lf 4228128799)) (node (lf 5436399685) (lf 7674521151578461880332) (lf 5436399685) (lf 5436399685)) (lf 1071985919098699946) (lf 15033171979)) (node (node (lf 3288670247) (lf 117661971955796) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 7453250300183650320406) (lf 62128917192783) (lf 62128917192783)) (lf 958549) (lf 9150566928849641881624))) (node (node (node (lf 1433745) (lf 8855464068462118993960) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328744) (lf 8855473099850629562452) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 120410617757850) (lf 8781587024572645507120) (lf 120410617757850) (lf 120410617757850)) (lf 3457325)) (node (node (lf 2214797321) (lf 9150422829054728552500) (lf 2214797321) (lf 2214797321)) (node (lf 104466155389082) (lf 7010483398720960593928) (lf 104466155389082) (lf 104466155389082)) (lf 7449927751) (lf 3391851)) (node (node (lf 8191210140627843104918) (lf 8855392018564662329398) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129206509478091) (lf 7010528436916257636364) (lf 129206509478091) (lf 129206509478091)) (lf 7449960551) (lf 1053965465221333003)) (node (node (lf 11812544648) (lf 125358956118106) (lf 11812544648) (lf 11812544648)) (node (lf 1080987069898653840) (lf 7010483408616565243930) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2039929) (lf 8412526031313100505116)))) (node (node (node (node (lf 286739) (lf 8265060165114212745244) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 8043735291414593568844) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307415701) (lf 7305766425083811184672) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (node (lf 12148162708) (lf 9150639022727563657306) (lf 12148162708) (lf 12148162708)) (node (lf 123710025195735) (lf 972891881875308612) (lf 123710025195735) (lf 123710025195735)) (lf 3244351)) (node (node (lf 120409073885339) (lf 8265096207105371308084) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663173) (lf 7674728314962298044424) (lf 1663173) (lf 1663173)) (lf 6913040425) (lf 3416479)) (node (node (lf 1008894837687255184) (lf 7896161328929044070458) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114912724033677) (lf 8781587004781436207116) (lf 114912724033677) (lf 114912724033677)) (lf 7584210993) (lf 8855247886883911794712))) (node (node (node (lf 11275468937) (lf 9150593952646429409308) (lf 11275468937) (lf 11275468937)) (node (lf 4228243499) (lf 8486529206778466173004) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061472918) (lf 891817184522125348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227927)) (node (node (lf 117110136316053) (lf 8412679162496524402732) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986125593821334) (lf 9150666049822886068324) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101321425) (lf 3375445)) (node (node (lf 85837127663780156267462668) (lf 8412724202890844700724) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369674949) (lf 7231790286609372577804) (lf 15369674949) (lf 15369674949)) (lf 61030076604459) (lf 1080956277062172679)) (node (node (lf 88859811120685952419553286) (lf 8855491099955487916090) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448523) (lf 7010456384819777716246) (lf 14027448523) (lf 14027448523)) (lf 811059) (lf 131951596797976))) (node (node (node (lf 112711552966797) (lf 117659019165736) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 8855419056655101018196) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794139) (lf 8781650069469870669862) (lf 1794139) (lf 1794139)) (lf 3195173)) (node (node (lf 100066162573463) (lf 9150620983040286703660) (lf 100066162573463) (lf 100066162573463)) (node (lf 34638576115739) (lf 5460866824533992112136) (lf 34638576115739) (lf 34638576115739)) (lf 1925347) (lf 3342687)) (node (node (lf 4228112407) (lf 125356540198966) (lf 4228112407) (lf 4228112407)) (node (lf 5436399625) (lf 6493947545257412608012) (lf 5436399625) (lf 5436399625)) (lf 7315742765) (lf 15704342539)) (node (node (lf 2751766537) (lf 126458065109076) (lf 2751766537) (lf 2751766537)) (node (lf 7584096337) (lf 972881983183503382) (lf 7584096337) (lf 7584096337)) (lf 974951) (lf 9150611964845915668504))) (node (node (node (lf 1695919) (lf 98967589650476) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 9150666041026793046100) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 7674728344649111994430) (lf 6241869901) (lf 6241869901)) (lf 3211569)) (node (node (lf 119307280507017) (lf 119858847760436) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124077) (lf 972865489569316872) (lf 4094124077) (lf 4094124077)) (lf 131407143526599) (lf 3539307)) (node (node (lf 53328528777233) (lf 8855464076158700388406) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698537163) (lf 8191120057635816423436) (lf 14698537163) (lf 14698537163)) (lf 110620845065368920025317422) (lf 6346382606463792283672)) (node (node (lf 90067113590792198824411146) (lf 136354072559706) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 8781415875692177211418) (lf 6107619411) (lf 6107619411)) (lf 893021) (lf 9150404801462079504412)))) (node (node (node (node (lf 1409392645) (lf 9150503880653881835548) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 8634031101774372962380) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761551593620) (lf 8781505950983259668512) (lf 118761551593620) (lf 118761551593620)) (lf 3293449)) (node (node (lf 14027071633) (lf 7822338316140471222316) (lf 14027071633) (lf 14027071633)) (node (lf 4228309031) (lf 8855464099248444571744) (lf 4228309031) (lf 4228309031)) (node (lf 1008928926708973726) (lf 999917878491463760) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3547567)) (node (node (lf 119859250954395) (lf 8855392017465150701620) (lf 119859250954395) (lf 119859250954395)) (node (lf 1728711) (lf 7674755336560062316552) (lf 1728711) (lf 1728711)) (lf 843817) (lf 3539325)) (node (node (lf 29140078338083) (lf 8855392020763685584954) (lf 29140078338083) (lf 29140078338083)) (node (lf 112713499443340) (lf 7010483405318030360596) (lf 112713499443340) (lf 112713499443340)) (lf 13577312605488510795824) (lf 102264782405656))) (node (node (node (lf 221195) (lf 9150638988642703196188) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 8855473095452583051340) (lf 7449600047) (lf 7449600047)) (node (lf 119311441764505) (lf 999906875724562468) (lf 119311441764505) (lf 119311441764505)) (lf 3375389)) (node (node (lf 116560313385109) (lf 8412697176895033917484) (lf 116560313385109) (lf 116560313385109)) (node (lf 8120623157) (lf 9150666053121420951658) (lf 8120623157) (lf 8120623157)) (lf 15101272225) (lf 3490133)) (node (node (lf 720662262378037388) (lf 8634103146174271488052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6912860231) (lf 972858892767887372) (lf 6912860231) (lf 6912860231)) (lf 13355929156955920744490) (lf 12080021511)) (node (node (lf 100067236446375) (lf 117661435084876) (lf 100067236446375) (lf 100067236446375)) (node (lf 13893198023) (lf 747680004066017302) (lf 13893198023) (lf 13893198023)) (lf 2023635) (lf 8855355973274968883224))) (node (node (node (lf 918828892453732493) (lf 126455112319016) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11216124826914660876304) (lf 8634085149367948017748) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12765570287955624935450) (lf 7674701312056231444522) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3211559)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (node (lf 11584825526706189451290) (lf 7674476113383164837896) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6778560549) (lf 3490145)) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (node (lf 565257) (lf 8191048000041778364428) (lf 565257) (lf 565257)) (lf 7315693645) (lf 16643981323)) (node (node (lf 401449) (lf 119861129461846) (lf 401449) (lf 401449)) (node (lf 132506252353741) (lf 7453367393773962166294) (lf 132506252353741) (lf 132506252353741)) (lf 7986798647) (lf 9150666008041444212760))) (node (node (node (lf 3288473613) (lf 9150395803058917769260) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 9150593984532266614870) (lf 12282405043) (lf 12282405043)) (node (lf 6510321693) (lf 7674737351848366751806) (lf 6510321693) (lf 6510321693)) (lf 3375413)) (node (node (lf 119307817394313) (lf 128654940913716) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094009373) (lf 118756382900232) (lf 4094009373) (lf 4094009373)) (lf 135805726941351) (lf 3457393)) (node (node (lf 10625756950164884619280) (lf 9150639002936354357302) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1679437) (lf 7231979437793722482700) (lf 1679437) (lf 1679437)) (lf 132507192058063) (lf 8855139800492854706200)) (node (node (lf 129205167038635) (lf 131956428636256) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698602707) (lf 972881983451938842) (lf 14698602707) (lf 14698602707)) (lf 7449862207) (lf 9150422815860589019164)))) (node (node (node (node (lf 188423) (lf 8634031075386093895708) (lf 188423) (lf 188423)) (node (lf 11611226252) (lf 9150548943038434689100) (lf 11611226252) (lf 11611226252)) (node (lf 12618104422856248672278) (lf 792724797103849508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162383)) (node (node (lf 1812127763) (lf 8855355984270085161004) (lf 1812127763) (lf 1812127763)) (node (lf 7986405399) (lf 8855491120846208843872) (lf 7986405399) (lf 7986405399)) (lf 1843297) (lf 3342663)) (node (node (lf 33537319477275) (lf 8855401024664405458996) (lf 33537319477275) (lf 33537319477275)) (node (lf 1017928978064261316) (lf 5534689831825006821388) (lf 1017928978064261316) (lf 1017928978064261316)) (lf 991333) (lf 3441023)) (node (node (lf 29140078338053) (lf 8855446063959214129210) (lf 29140078338053) (lf 29140078338053)) (node (lf 6376005711) (lf 7010528441314304147476) (lf 6376005711) (lf 6376005711)) (lf 132507124760752) (lf 112160387203096))) (node (node (node (lf 42333143965709) (lf 98967321215016) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040468655) (lf 9150666036628746534988) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493337) (lf 7231979452087373643814) (lf 123709622493337) (lf 123709622493337)) (lf 3490077)) (node (node (lf 47832447000599) (lf 8634085127377715462188) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557105689) (lf 936836691275677728) (lf 3557105689) (lf 3557105689)) (lf 6913040483) (lf 3490135)) (node (node (lf 87971467526284) (lf 8855491096656953032756) (lf 87971467526284) (lf 87971467526284)) (node (lf 14430101703) (lf 6272568601973985820684) (lf 14430101703) (lf 14430101703)) (lf 130857656139978) (lf 13690830859)) (node (node (lf 1384489) (lf 126457528238156) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 999881586956861462) (lf 16040714439) (lf 16040714439)) (lf 1728691) (lf 8412679151501408124952))) (node (node (node (lf 253963) (lf 9150503887250951602216) (lf 253963) (lf 253963)) (node (lf 97318390276241) (lf 8634103163766457532500) (lf 97318390276241) (lf 97318390276241)) (node (lf 120410684874907) (lf 972881984928333872) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 2214797335) (lf 102266661453876) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 7305586267904576503816) (lf 105015911211163) (lf 105015911211163)) (lf 15369781444) (lf 3424613)) (node (node (lf 14966579355) (lf 8486421108292781178934) (lf 14966579355) (lf 14966579355)) (node (lf 12175328513094859710474) (lf 855760899175383052) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 7584211051) (lf 1053959967663112203)) (node (node (lf 11812544678) (lf 128657222615126) (lf 11812544678) (lf 11812544678)) (node (lf 1008921229322190992) (lf 7674737329858134196246) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712130743) (lf 8633850931400998748188))) (node (node (node (lf 5435957257) (lf 8633913990591875072044) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 8855491115348650704982) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 972888582937722942) (lf 1826911) (lf 1826911)) (lf 3277113)) (node (node (lf 972865490711134344) (lf 8043699249423435006004) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11732412989545260630046) (lf 972874285662470152) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1108016365720846502) (lf 3424627)) (node (node (lf 88521223381137) (lf 119859250413626) (lf 88521223381137) (lf 88521223381137)) (node (lf 44535388872717) (lf 8191210129628363997196) (lf 44535388872717) (lf 44535388872717)) (lf 1080995317913796814) (lf 7895963151853741735960)) (node (node (lf 1053944579064430763) (lf 131956697071716) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 46734814781461) (lf 8191291202118238208026) (lf 46734814781461) (lf 46734814781461)) (lf 210014103650366) (lf 119857237147676))))) (node (node (node (node (node (lf 286725) (lf 131951865233436) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 131957099724906) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726246480931749908) (lf 7674638256163890004000) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195139)) (node (node (lf 10805715085) (lf 119858310889516) (lf 10805715085) (lf 10805715085)) (node (lf 3557072917) (lf 8855464095949909688410) (lf 3557072917) (lf 3557072917)) (node (lf 6376087639) (lf 1071975471321563198) (lf 6376087639) (lf 6376087639)) (lf 3506491)) (node (node (lf 50031738724379) (lf 9150503893848021368884) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844126878) (lf 8191210127429340741640) (lf 105015844126878) (lf 105015844126878)) (lf 7584145509) (lf 3219847)) (node (node (lf 1008894837821505688) (lf 131953878499386) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114912724082885) (lf 972888579582279692) (lf 114912724082885) (lf 114912724082885)) (lf 1974385) (lf 8412490000317058220056))) (node (node (node (lf 92919001391241) (lf 9150566931048665137180) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228259887) (lf 8634085144969901506636) (lf 4228259887) (lf 4228259887)) (node (lf 8191327264458147414166) (lf 855780690384781348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326223)) (node (node (lf 46732801187861) (lf 8855392013067104190508) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 9150621013826612281444) (lf 855784546461073558) (lf 855784546461073558)) (lf 1585320401323032608) (lf 3391821)) (node (node (lf 33537050976269) (lf 8634058110177997701172) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042086981) (lf 6272559594774731063308) (lf 55531042086981) (lf 55531042086981)) (lf 991273) (lf 10200743947)) (node (node (lf 88858040197222780681601030) (lf 9150611983537613340730) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 8781650059574266019860) (lf 6375989319) (lf 6375989319)) (lf 974931) (lf 125354526933016))) (node (node (node (lf 95118293082253) (lf 102265856147496) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 8265123246295321624660) (lf 16040452263) (lf 16040452263)) (node (lf 1117012018962530456) (lf 972885282792177702) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3277089)) (node (node (lf 118208171548823) (lf 9150611975841031946284) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511308763640348606488) (lf 999913474338046032) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 1876195) (lf 3490139)) (node (node (lf 6375612447) (lf 117659958689846) (lf 6375612447) (lf 6375612447)) (node (lf 581701) (lf 5903651734897633214476) (lf 581701) (lf 581701)) (lf 7584194667) (lf 15301640199)) (node (node (lf 2751782921) (lf 119860995244116) (lf 2751782921) (lf 2751782921)) (node (lf 6510223437) (lf 7010555464011580047382) (lf 6510223437) (lf 6510223437)) (lf 958517) (lf 8855446045267516456984))) (node (node (node (lf 1695889) (lf 9150611973642008690728) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328720) (lf 9150621005030519259220) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999919527894007962) (lf 1071975470382039088) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506477)) (node (node (lf 88520954929301) (lf 112162266251316) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816283967642) (lf 7231844327605877866504) (lf 102816283967642) (lf 102816283967642)) (lf 7449927719) (lf 3441003)) (node (node (lf 1318945) (lf 9150548930943806783542) (lf 1318945) (lf 1318945)) (node (lf 14698520779) (lf 7305676342096147333132) (lf 14698520779) (lf 14698520779)) (lf 61030076833871) (lf 1080987063388209163)) (node (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 999883785980117018) (lf 1728595) (lf 1728595)) (lf 16712130777) (lf 8633886960198017777692)))) (node (node (node (node (lf 9518673074317735018500) (lf 8412634117704157593628) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 90673421238059478307651596) (lf 8265096220299510841420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118761551708356) (lf 7674701306558673305632) (lf 118761551708356) (lf 118761551708356)) (lf 3211529)) (node (node (lf 11879456905) (lf 128654404042796) (lf 11879456905) (lf 11879456905)) (node (lf 12148162708) (lf 9150666044325327929434) (lf 12148162708) (lf 12148162708)) (node (lf 122610245099727) (lf 972891882009526342) (lf 122610245099727) (lf 122610245099727)) (lf 3277119)) (node (node (lf 120409073901723) (lf 8412670159695316156468) (lf 120409073901723) (lf 120409073901723)) (node (lf 1728709) (lf 972885280778911752) (lf 1728709) (lf 1728709)) (lf 925799) (lf 3441021)) (node (node (lf 2617548835) (lf 8265096210403906191418) (lf 2617548835) (lf 2617548835)) (node (lf 114362968260804) (lf 1071975467966119948) (lf 114362968260804) (lf 114362968260804)) (lf 62129856716849) (lf 100065759117336))) (node (node (node (lf 11275534473) (lf 8486529180390187106332) (lf 11275534473) (lf 11275534473)) (node (lf 7449468971) (lf 8634103159368411021388) (lf 7449468971) (lf 7449468971)) (node (lf 9076798001593970114710) (lf 936853181466918948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 117110136348821) (lf 8634040091381441675308) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220062870) (lf 8855491124144743727206) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025113761) (lf 3391829)) (node (node (lf 88521223397525) (lf 8486511179185817124916) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377247941) (lf 7305577262904345001996) (lf 125908377247941) (lf 125908377247941)) (lf 13355938164705535475786) (lf 1080956277062172683)) (node (node (lf 100617059377319) (lf 9150639005135377612858) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448519) (lf 7010483406417541988374) (lf 14027448519) (lf 14027448519)) (lf 679987) (lf 136349643374616))) (node (node (node (lf 94568470151309) (lf 119858042454056) (lf 94568470151309) (lf 94568470151309)) (node (lf 11215841098488869093392) (lf 9150566961834990714964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909840411) (lf 972874287944171562) (lf 52232909840411) (lf 52232909840411)) (lf 3227941)) (node (node (lf 117658348617879) (lf 8855491092258906521644) (lf 117658348617879) (lf 117658348617879)) (node (lf 34638576050203) (lf 5682227753418909384712) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 3375457)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (node (lf 581641) (lf 7010456379322219577356) (lf 581641) (lf 581641)) (lf 7584194661) (lf 16107044871)) (node (node (lf 335909) (lf 128657088397396) (lf 335909) (lf 335909)) (node (lf 6510223377) (lf 8191210135125922136086) (lf 6510223377) (lf 6510223377)) (lf 974935) (lf 8855473066865280729112))) (node (node (node (lf 113261375897744) (lf 7527082324569524437036) (lf 113261375897744) (lf 113261375897744)) (node (lf 3691421747) (lf 8412697199984778100822) (lf 3691421747) (lf 3691421747)) (node (lf 6241869853) (lf 972885284402790462) (lf 6241869853) (lf 6241869853)) (lf 3244337)) (node (node (lf 88520954912905) (lf 123157382692916) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094124061) (lf 8191075019440519381000) (lf 4094124061) (lf 4094124061)) (lf 131407143526567) (lf 3285391)) (node (node (lf 10625473221738958618640) (lf 9150611981338590085174) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15772278987) (lf 8781415867995595816972) (lf 15772278987) (lf 15772278987)) (lf 132507192090855) (lf 85772107743256)) (node (node (lf 90068884478223274941366282) (lf 125359358771296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 8191147086930162090010) (lf 14430150867) (lf 14430150867)) (lf 892989) (lf 102265050841116)))) (node (node (node (node (lf 2483134469) (lf 8043735265026314502172) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470540) (lf 8855392030659290234956) (lf 96768634470540) (lf 96768634470540)) (node (lf 1761367) (lf 8191237162221244547104) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 14027202705) (lf 8412634126500250615852) (lf 14027202705) (lf 14027202705)) (node (lf 4228309015) (lf 9150612004428334268512) (lf 4228309015) (lf 4228309015)) (node (lf 1008928926708908190) (lf 1071975472529522768) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211591)) (node (node (lf 119859250970779) (lf 9150539922645040398388) (lf 119859250970779) (lf 119859250970779)) (node (lf 1859783) (lf 972891877848776712) (lf 1859783) (lf 1859783)) (lf 8121098341) (lf 3359103)) (node (node (lf 55528894275619) (lf 9150539925943575281722) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362968211596) (lf 972865490374623252) (lf 114362968211596) (lf 114362968211596)) (lf 16175194321) (lf 8412553050711841521688))) (node (node (node (lf 352267) (lf 9150666010240467468316) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 9150621000632472748108) (lf 11879702699) (lf 11879702699)) (node (lf 123709622509721) (lf 1071978764487606308) (lf 123709622509721) (lf 123709622509721)) (lf 3391773)) (node (node (lf 116560313417877) (lf 8486484153190006341676) (lf 116560313417877) (lf 116560313417877)) (node (lf 3691323417) (lf 855760902866583564) (lf 3691323417) (lf 3691323417)) (lf 15101206689) (lf 3359063)) (node (node (lf 87971467575444) (lf 8855464075059188760628) (lf 87971467575444) (lf 87971467575444)) (node (lf 6912925767) (lf 8191020978444014092300) (lf 6912925767) (lf 6912925767)) (lf 13355938164155175485482) (lf 12080021515)) (node (node (lf 126455515512999) (lf 119860458373196) (lf 126455515512999) (lf 126455515512999)) (node (lf 14966972619) (lf 765694402843934742) (lf 14966972619) (lf 14966972619)) (lf 2023603) (lf 9150503878454858579992))) (node (node (node (lf 112161730035853) (lf 128654135607336) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318524526761) (lf 8855446078252865290324) (lf 97318524526761) (lf 97318524526761)) (node (lf 12765561280206010400794) (lf 972881984525680682) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227943)) (node (node (lf 18143619768341) (lf 7896026217641687826484) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834533905444192282) (lf 7010429355525432049672) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 107598678076771388835266596) (lf 3514795)) (node (node (lf 14966595743) (lf 7822338321638029361206) (lf 14966595743) (lf 14966595743)) (node (lf 663561) (lf 8781343810401557757964) (lf 663561) (lf 663561)) (lf 7315693613) (lf 981896874993221643)) (node (node (lf 335881) (lf 123159664394326) (lf 335881) (lf 335881)) (node (lf 123709085556881) (lf 7674728322658879438870) (lf 123709085556881) (lf 123709085556881)) (lf 7986667575) (lf 92369446043676))) (node (node (node (lf 5435957261) (lf 100067101294636) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 8855464093750886432854) (lf 12550840499) (lf 12550840499)) (node (lf 6241820749) (lf 972886383914434622) (lf 6241820749) (lf 6241820749)) (lf 3424565)) (node (node (lf 720660063086346376) (lf 131953475846196) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 6494001586253917896712) (lf 1564735) (lf 1564735)) (lf 131407143297191) (lf 3482023)) (node (node (lf 88521357631641) (lf 9150666024534118629430) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535388921925) (lf 7453340366678639755276) (lf 44535388921925) (lf 44535388921925)) (lf 132507192058031) (lf 9150287705672744402968)) (node (node (lf 129205167055019) (lf 136354475212896) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761491) (lf 8191210137324945391642) (lf 1761491) (lf 1761491)) (lf 210014640652382) (lf 112160655638556)))) (node (node (node (node (lf 319495) (lf 9150539909450900865052) (lf 319495) (lf 319495)) (node (lf 11812577420) (lf 8265123241897275113548) (lf 11812577420) (lf 11812577420)) (node (lf 122610110881991) (lf 855775192826560548) (lf 122610110881991) (lf 122610110881991)) (lf 3211535)) (node (node (lf 1220629) (lf 9150503889449974857772) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 9150639026026098540640) (lf 34638307581975) (lf 34638307581975)) (lf 53332689952801) (lf 3195211)) (node (node (lf 15944730714125) (lf 9150548929844295155764) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 5682263784414951669772) (lf 1613893) (lf 1613893)) (lf 8120999977) (lf 3473791)) (node (node (lf 55528894341157) (lf 9150593969139103825978) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 8191237155624174780436) (lf 7449747535) (lf 7449747535)) (lf 958563) (lf 116558433779736))) (node (node (node (lf 42333143932933) (lf 8043591156435308150824) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745452199) (lf 8043744303011894837332) (lf 11745452199) (lf 11745452199)) (node (lf 136903762026649) (lf 7305766428382346068006) (lf 136903762026649) (lf 136903762026649)) (lf 3522845)) (node (node (lf 84022336846697872777953286) (lf 9150593961442522431532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120606761) (lf 936853183950094398) (lf 8120606761) (lf 8120606761)) (lf 7181475939) (lf 3359067)) (node (node (lf 1302559) (lf 9150666023434607001652) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 6493929530858903093260) (lf 15503843527) (lf 15503843527)) (lf 130857656139946) (lf 14227767307)) (node (node (lf 2751782949) (lf 128656551526476) (lf 2751782949) (lf 2751782949)) (node (lf 16040845519) (lf 972868789043773462) (lf 16040845519) (lf 16040845519)) (lf 135255098540210) (lf 9150548914451132366872))) (node (node (node (lf 647199) (lf 9150539916047970631720) (lf 647199) (lf 647199)) (node (lf 132503030833321) (lf 8855464092651374805076) (lf 132503030833321) (lf 132503030833321)) (node (lf 122060489244874) (lf 8191210149419573297200) (lf 122060489244874) (lf 122060489244874)) (lf 3162411)) (node (node (lf 1677910025) (lf 7822257255745224917044) (lf 1677910025) (lf 1677910025)) (node (lf 102816351084699) (lf 7674521149379438624776) (lf 102816351084699) (lf 102816351084699)) (lf 15369781444) (lf 3457381)) (node (node (lf 12819095703) (lf 9150503894947532996662) (lf 12819095703) (lf 12819095703)) (node (lf 12175328519692063694858) (lf 118756651335692) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 7584211047) (lf 1080981565829988363)) (node (node (lf 96768366002312) (lf 131955757547606) (lf 96768366002312) (lf 96768366002312)) (node (lf 1080978823360118928) (lf 7674755344256643710998) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16577781975) (lf 9150359765465805717532))) (node (node (node (lf 3288604689) (lf 9150422824656682041388) (lf 3288604689) (lf 3288604689)) (node (lf 4094074931) (lf 9150639020528540401750) (lf 4094074931) (lf 4094074931)) (node (lf 53332690034775) (lf 972891881472655422) (lf 53332690034775) (lf 53332690034775)) (lf 3309881)) (node (node (lf 972865490711117960) (lf 8412634130898297126964) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911309487) (lf 7231979435594699227144) (lf 105015911309487) (lf 105015911309487)) (lf 1071983720075411622) (lf 3506547)) (node (node (lf 123705863938201) (lf 123157785346106) (lf 123705863938201) (lf 123705863938201)) (node (lf 51132458639373) (lf 8191237151226128269324) (lf 51132458639373) (lf 51132458639373)) (lf 1080995317913796782) (lf 6715389545532692463640)) (node (node (lf 128655344107691) (lf 136354743648356) (lf 128655344107691) (lf 128655344107691)) (node (lf 51132995510293) (lf 8781650062872800903194) (lf 51132995510293) (lf 51132995510293)) (lf 2040049) (lf 123155772080156))))) (node (node (node (node (node (lf 155659) (lf 136349911810076) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 136355146301546) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509764628) (lf 8781442900588476366880) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3318163)) (node (node (lf 11879456909) (lf 123156845821996) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 9150612001129799385178) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376087631) (lf 7674737355146901635140) (lf 6376087631) (lf 6376087631)) (lf 3522875)) (node (node (lf 102815008792731) (lf 7896161325630509187124) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015575691422) (lf 7305793433487435923464) (lf 105015575691422) (lf 105015575691422)) (lf 8121016421) (lf 3375485)) (node (node (lf 1008894837821505680) (lf 136351925076026) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912724082829) (lf 8191264172823892541452) (lf 114912724082829) (lf 114912724082829)) (lf 7584211053) (lf 9150359763266782461976))) (node (node (node (lf 92369178460297) (lf 8412724189696705167388) (lf 92369178460297) (lf 92369178460297)) (node (lf 7449485359) (lf 8855446073854818779212) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571222) (lf 118759067353124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 99516339658901) (lf 9150539918246993887276) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161190) (lf 8855491123045232099428) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025179345) (lf 3457357)) (node (node (lf 85837127663781805736280084) (lf 8855419039062914973748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295867589) (lf 6493920523659648335884) (lf 14295867589) (lf 14295867589)) (lf 1925227) (lf 10469212171)) (node (node (lf 88859811084653856798556166) (lf 8855473085556978401338) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 5903651740395191353366) (lf 7449731143) (lf 7449731143)) (lf 974899) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 112161460944936) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 8412697198885266473044) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867454570648) (lf 8191246172719034187814) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293473)) (node (node (lf 118209782161559) (lf 8634112148975479734316) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405189058061467672) (lf 1071971068376105040) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 15772475619) (lf 3539291)) (node (node (lf 2080595991) (lf 119858981978166) (lf 2080595991) (lf 2080595991)) (node (lf 4765294601) (lf 6125012663782550487052) (lf 4765294601) (lf 4765294601)) (lf 7315742821) (lf 15301640203)) (node (node (lf 335911) (lf 123159530176596) (lf 335911) (lf 335911)) (node (lf 7583965261) (lf 7305766419586253045782) (lf 7583965261) (lf 7583965261)) (lf 2023543) (lf 8486529178191163850776))) (node (node (node (lf 1433759) (lf 9150620980841263448104) (lf 1433759) (lf 1433759)) (node (lf 1080961229026295952) (lf 8855491114249139077204) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6510321755) (lf 8781650074967428808752) (lf 6510321755) (lf 6510321755)) (lf 3522861)) (node (node (lf 84122774184073) (lf 116560312827956) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 7305631303900850290696) (lf 855786745484361882) (lf 855786745484361882)) (lf 6912794663) (lf 3457387)) (node (node (lf 53328528793629) (lf 8412724203990356328502) (lf 53328528793629) (lf 53328528793629)) (node (lf 15772262603) (lf 7453250294686092181516) (lf 15772262603) (lf 15772262603)) (lf 7449960527) (lf 1080989262411497479)) (node (node (lf 58827026571307) (lf 128657491050586) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839167571) (lf 6494019610548032061466) (lf 5839167571) (lf 5839167571)) (lf 16712122584) (lf 9150395794262824747036)))) (node (node (node (node (lf 872488965) (lf 8486421093999130017820) (lf 872488965) (lf 872488965)) (node (lf 90673421238057828838834188) (lf 8412670172889455689804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118761551708308) (lf 972881983854592032) (lf 118761551708308) (lf 118761551708308)) (lf 3227913)) (node (node (lf 14026940553) (lf 131952938975276) (lf 14026940553) (lf 14026940553)) (node (lf 1482900) (lf 8486529217773582450784) (lf 1482900) (lf 1482900)) (node (lf 122610245099679) (lf 8781650087062056714310) (lf 122610245099679) (lf 122610245099679)) (lf 3309887)) (node (node (lf 102265185861787) (lf 8486457135990288580660) (lf 102265185861787) (lf 102265185861787)) (node (lf 1859781) (lf 7674737322161552801800) (lf 1859781) (lf 1859781)) (lf 991335) (lf 3473789)) (node (node (lf 2885984291) (lf 8412670162993851039802) (lf 2885984291) (lf 2885984291)) (node (lf 936861435992506508) (lf 8781650055176219508748) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584194641) (lf 8855256894083166552088))) (node (node (node (lf 92369178460297) (lf 8855464061865049227292) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228243495) (lf 8855464088253328293964) (lf 4228243495) (lf 4228243495)) (node (lf 123709622509781) (lf 118760006991908) (lf 123709622509781) (lf 123709622509781)) (lf 3293463)) (node (node (lf 98966516727957) (lf 8855401020266358947884) (lf 98966516727957) (lf 98966516727957)) (node (lf 3691421737) (lf 9150639029324633423974) (lf 3691421737) (lf 3691421737)) (lf 15101321377) (lf 3424597)) (node (node (lf 88521223397517) (lf 8634085131775761973300) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554316997) (lf 7453151215494289850380) (lf 125358554316997) (lf 125358554316997)) (lf 13355938164705535475754) (lf 11543085063)) (node (node (lf 127005338443943) (lf 9150666026733141884986) (lf 127005338443943) (lf 127005338443943)) (node (lf 14966989007) (lf 972865490508840982) (lf 14966989007) (lf 14966989007)) (lf 13651122103079349665842) (lf 8265060162915189489688))) (node (node (node (lf 112160656195725) (lf 123156577386536) (lf 112160656195725) (lf 112160656195725)) (node (lf 91882494582086001678942224) (lf 8412724220483030745172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12765570287955625001034) (lf 7231979454286396899370) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3309861)) (node (node (lf 117659959230615) (lf 9150638997438796218412) (lf 117659959230615) (lf 117659959230615)) (node (lf 11584834534455804051498) (lf 7231754255613330292744) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 7315693637) (lf 3408225)) (node (node (lf 10805829787) (lf 128655075131446) (lf 10805829787) (lf 10805829787)) (node (lf 663621) (lf 7453178237092054122508) (lf 663621) (lf 663621)) (lf 7584194637) (lf 16107044875)) (node (node (lf 2751766537) (lf 131955623329876) (lf 2751766537) (lf 2751766537)) (node (lf 123709085573325) (lf 8781505945485701529622) (lf 123709085573325) (lf 123709085573325)) (lf 974903) (lf 9150620972045170425880))) (node (node (node (lf 1140957193) (lf 7822230229749414133804) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 9150566962934502342742) (lf 3959857203) (lf 3959857203)) (node (lf 6510321749) (lf 8191237178713918963774) (lf 6510321749) (lf 6510321749)) (lf 3260721)) (node (node (lf 119307817394325) (lf 125356405981236) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074925) (lf 747672307484622856) (lf 4094074925) (lf 4094074925)) (lf 127008828350631) (lf 3309935)) (node (node (lf 87046200935750735069642768) (lf 8855473083357955145782) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15772377291) (lf 7010555458514021908492) (lf 15772377291) (lf 15772377291)) (lf 132507192090831) (lf 8043483061248158040088)) (node (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698586323) (lf 7231979445490303877146) (lf 14698586323) (lf 14698586323)) (lf 761917) (lf 8412553052910864777244)))) (node (node (node (node (lf 4630814725) (lf 8265096193911231774748) (lf 4630814725) (lf 4630814725)) (node (lf 11812577450) (lf 9150539935839179931724) (lf 11812577450) (lf 11812577450)) (node (lf 52232641372183) (lf 8781587015776552484896) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 7674638256168252833928) (lf 8486421102795223040044) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691307031) (lf 8855473106447699329120) (lf 3691307031) (lf 3691307031)) (node (lf 1008928926440472734) (lf 8781650092559614853200) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227975)) (node (node (lf 1286173) (lf 8043744285419708792884) (lf 1286173) (lf 1286173)) (node (lf 1728715) (lf 8781587002582412951560) (lf 1728715) (lf 1728715)) (lf 925797) (lf 3383707)) (node (node (lf 55528357437477) (lf 9150548933142830039098) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 8191075026037589147668) (lf 1695823) (lf 1695823)) (lf 132507191877809) (lf 8855274908481676066840))) (node (node (node (lf 614411) (lf 94569274638376) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 8855491109851092566092) (lf 11879702695) (lf 11879702695)) (node (lf 136903762043033) (lf 7453250308979743342630) (lf 136903762043033) (lf 136903762043033)) (lf 3440925)) (node (node (lf 954862087519273109) (lf 9150566939844758159404) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120623145) (lf 936831193717538838) (lf 8120623145) (lf 8120623145)) (lf 1013431976446263456) (lf 3408215)) (node (node (lf 87971467575436) (lf 9150611980239078457396) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630687948871) (lf 8781316788803793485836) (lf 56630687948871) (lf 56630687948871)) (lf 131407411765419) (lf 12214255627)) (node (node (lf 126456052383911) (lf 123158993305676) (lf 126456052383911) (lf 126456052383911)) (node (lf 16040714443) (lf 792716001010810902) (lf 16040714443) (lf 16040714443)) (lf 1859795) (lf 8043744270026546003992))) (node (node (node (lf 253969) (lf 131952670539816) (lf 253969) (lf 253969)) (node (lf 132503030849709) (lf 9150593983432754987092) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066907) (lf 8191210146121038413866) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 1677910037) (lf 8855256909476329340980) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276715) (lf 7010438362724686807048) (lf 105015911276715) (lf 105015911276715)) (lf 15369781444) (lf 3375461)) (node (node (lf 10671579287) (lf 8265060179407863906358) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 7453205258689818394636) (lf 1663051) (lf 1663051)) (lf 7315497005) (lf 1008918473160097803)) (node (node (lf 97318121824393) (lf 125358687682646) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178579089) (lf 972885281718435862) (lf 132505178579089) (lf 132505178579089)) (lf 16712130791) (lf 94568469331996))) (node (node (node (lf 2214731785) (lf 9150404810258172526636) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 8855473100950141190230) (lf 12550856883) (lf 12550856883)) (node (lf 6241820701) (lf 8191246185913173721150) (lf 6241820701) (lf 6241820701)) (lf 3473717)) (node (node (lf 972865490711134356) (lf 136351522422836) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4228341815) (lf 7674593206973476683784) (lf 4228341815) (lf 4228341815)) (lf 135805189808295) (lf 3359091)) (node (node (lf 123705863954589) (lf 116560715481146) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921869) (lf 7674701295563557027852) (lf 44535388921869) (lf 44535388921869)) (lf 131407411994831) (lf 6715371531134182948888)) (node (node (lf 102266259734699) (lf 126459138850916) (lf 102266259734699) (lf 102266259734699)) (node (lf 1794259) (lf 8781505947684724785178) (lf 1794259) (lf 1794259)) (lf 210014640652350) (lf 116558702215196)))) (node (node (node (node (lf 581639) (lf 9150548916650155622428) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 9150566957436944203852) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 118758396182564) (lf 122610110881943) (lf 122610110881943)) (lf 3244303)) (node (node (lf 29139004497941) (lf 8412670155297269645356) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 9150666047623862812768) (lf 100617327796375) (lf 100617327796375)) (lf 1585320401457348688) (lf 3244363)) (node (node (lf 33537051025429) (lf 8265123228703135580212) (lf 33537051025429) (lf 33537051025429)) (node (lf 5704884293) (lf 5903624713299868942348) (lf 5704884293) (lf 5704884293)) (lf 827433) (lf 3506559)) (node (node (lf 55528894275589) (lf 8486529196882861523002) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 972891878654083092) (lf 5302214727) (lf 5302214727)) (lf 958547) (lf 117657945423896))) (node (node (node (lf 42334217805837) (lf 9150395800859894513704) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 8265105231896812109908) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930329) (lf 972881984257245222) (lf 136904298930329) (lf 136904298930329)) (lf 3178785)) (node (node (lf 84023517438318590189256710) (lf 8486529189186280128556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120606745) (lf 999903578733396030) (lf 8120606745) (lf 8120606745)) (lf 7181492323) (lf 3391835)) (node (node (lf 2214846491) (lf 9150422830154240180278) (lf 2214846491) (lf 2214846491)) (node (lf 15503909063) (lf 7231799293808627335180) (lf 15503909063) (lf 15503909063)) (lf 130857655943338) (lf 14362001419)) (node (node (lf 22542605918217) (lf 131955086458956) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 8191102048734865047574) (lf 1712209) (lf 1712209)) (lf 991349) (lf 8265123213309972791320))) (node (node (node (lf 81605370723245044590002182) (lf 9150593959243499175976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833297) (lf 9150611997831264501844) (lf 132503030833297) (lf 132503030833297)) (node (lf 122060489244826) (lf 972885283463266352) (lf 122060489244826) (lf 122060489244826)) (lf 3195179)) (node (node (lf 2214797333) (lf 8412553066105004310580) (lf 2214797333) (lf 2214797333)) (node (lf 104466155454634) (lf 972859992011096072) (lf 104466155454634) (lf 104466155454634)) (lf 1876164) (lf 3506533)) (node (node (lf 14966579351) (lf 8265096208204882935862) (lf 14966579351) (lf 14966579351)) (node (lf 13893214411) (lf 7453232280287582666764) (lf 13893214411) (lf 13893214411)) (lf 7584211023) (lf 1008926169741606923)) (node (node (lf 11342758024) (lf 136353804124246) (lf 11342758024) (lf 11342758024)) (node (lf 8855446076609906966672) (lf 972891878788300822) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16577781943) (lf 98966515908636))) (node (node (node (lf 5436088337) (lf 112161729380396) (lf 5436088337) (lf 5436088337)) (node (lf 3557187621) (lf 9150666042126304673878) (lf 3557187621) (lf 3557187621)) (node (lf 6510338139) (lf 8191291221909447508030) (lf 6510338139) (lf 6510338139)) (lf 3359035)) (node (node (lf 1269787) (lf 8486421107193269551156) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 7305766411889671651336) (lf 105015911309471) (lf 105015911309471)) (lf 1108012517094375590) (lf 3252619)) (node (node (lf 123705863938193) (lf 125356808634426) (lf 123705863938193) (lf 123705863938193)) (node (lf 100344827939109294114947140) (lf 7453376395475658784780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1080995317913600174) (lf 6862963498122637312024)) (node (node (lf 128655344124075) (lf 128658296356966) (lf 128655344124075) (lf 128655344124075)) (node (lf 12544308438262509879364) (lf 999887084515000352) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2040033) (lf 125354795368476))))))
set_option maxRecDepth 524288 in
private def p25512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88c272858b19ba069a668c2470b01326e3038250849f163412841ed8442093c0f64717848e0c12389ccd109a91c4614b86fb9aea18b4697465d81120e2c0284005840a088401a86fb000a1972385c0350406063c32e4709861e0c342de47058046349c6974661848e0c1a326c1a10c9a1982381c0e30c311c0638786ff8da6127a156c6a90e1d0a9615285b505591976110865c8df700c469c40438062010a32cc01d0cb1017e00e805e8df3050469846f7844a094237ac0370df10e861d08d3c8de305046be40238032008a26ac5c109a9069600e81a483db00d40f64041806201021adc03706b50ce600f8338835300740d441a7803a069a0d5c01d035502fe00d80be8183006c06040bd803602f2377c3c919350a1e2e282868807170c20144078b86101a202c5c3080910062e1840086bb00dc1ae43ff8b860ffa36dc7010df51ae638086b88dab1c0436d46a58e161c22349c70b0d4918d638586348cf31bfc33c464d8dfe193230dc7030c351a1e34986868ccf1a4c333463d8d2618f2369c6d50da51b1636a86c48d771b5435d46b38daa1aca354c6d50d5118ee36a863a8dcf1bd437346a78dea1a9a36ec6f50db91bb638b86f68dc31c5c37046918d221bc2365c6910d951b2636486ee8cfb1b2433e464f8d92193a33dc6ed0cf5191637686448c971c1432545f18e2617c2387c7110be11c2638485f08e0f1c1c2f8470d8e1e17c237ec70d0be116be37e85ae8def1bdc2d7461980ee006430c4d75803a35d2697c09b003634ba661c08f1985361e04180289b0b091c6ad46198c32008a6c1c15101ca032a6c0c17d0c05198e37a86629aff08946b7c07d0499197632e81ec9a6f0a4c005465f9a6e197a68ec149003a0a746b7468f892a125c345c3f308c51956364868e801708bc00e81490016195468e4003828e0a5c00146558caa1bfc34548a9890222a2350c6910d4135f604c80d50179359e0ad8d669af702340154d79886a00a26bbc095075a01b26b3c0951a870ebc03640439a86010a013c0e7004d19c66b3817280bf19c402f4d75845234726b9c0951a9d1a5634a869d8e0a1a726a7c23500d934ae12f806c9a53021c68fc23700d914a62948cb28c4b189402f46f98a560d7230dc61b00bd1a3602f861b0e06353a32ccd1f034d0b3638586f90b5d002e16682fa8007006400186c90cb2069400580051a51000e00c86130c5e000a338c67103551876376868c8c0b017c6958172801b003402f861d0c0935c603583e08d371a4434d4d439a86017a30ccd5102d9183e30786189adf026c05e4d6d88ce0fac23e84509ad708e418241eb806a07aa6b4c7190d031c2c3404d678c56190a6b2c2370365358e03080269ac31c6435fc70b0d7d188e311805e99b71aec36a871e8d5b1c2c356465d8cba336c1264d5f8b9a12042fc4d5d84e20bdc1684d5b876201b26acc3bd0929355e041804c9aab01840264d538dfe19526a8c6430c1f1bfc3074d4f8cd2094233fc7170cfd35361858394849f197c69b824e8c2f1c1430b4d4b9a32093a659c5af0be232cc37b4d498e2a17e26a3c5bf1a8b344438ac5f119661c52338c6710ca9350600e8d409a87186c38186148c3f187c02f46978dfe1a5a6a0c191034d34fe0f489a69a7b105c19c4d3b81361882001c023000602f269cc041049a185c69bc7050cd534d61d5806c9a6734cc02f46218c42017a315c6ff0c5534ce31586718dfe187a310c62119aa02f2303c6070ce1189e38186269a63006c008807701b21bce011805f0de6182a697c1470179194638186508c3b1c1430e4d2d82da017c695c6f30c7d18b631686ed0cad34a605e80231a4f189c381860a9a4b01f468d4d238c0e1962690c7190dc71c2c3714d1f8cb2017c30386229a3b06440d24d1b849a346602f86690de71c0c30d46098c121bca181c47f093d0c0618180670601345e23981690941345606382aa9a27011c1ca4d118b9217e22e8c5d1066a1062687c273051534360b083051a1701ac24b4d0987da10c46814d078b9e17e2682c0a71a01340e056840e9a0309d41454cff893e33f6356870b0d9d33ee054813499f30fb42198ccf8152103a33ac5f1199e19d267bc27501560a2a37dc6fb0b5d1abe38086ae8d7b1af438b863299eb1b1436a868499e71aac678c7170d7933be2d786c10e021bea676c4190d561ad638b86b499d707e41714ce98e0219d2673c5d50176106a672c23f03ed338e11e81f887c70da41c643d987b201941f14ce18b860f9c1ff4cdf962a0d245884cdd849e194466dc7030cd13366030806509291a26381868883070194034818299af022c076802899ab1bb43164cd384ea0a22668c5f10db6333e380870c999b0ef40364ccb8bae179a0c5c08b01e600a20c2c18b00c20612664c3af07c1331e0338186885702441324425885616cc2124cc5875e0f84030849489270c242124491892601a42484cc3875a0f82660c08f005512b60aa84ad197f0ebc24a4cbd811e00a265dc5bb051132e623583590a9232de2278cb58be21af4659c7170e0d32c612081fa8db31c2c36c420b841632be2f886630dea1c3a656c5bb0b6606c41554cab88d60d6422a4ca989ea3282653c46708a1329638b8714994720141768984994308f40dc4c9f88ce11f464ec3eb089d326e2a7847106fd32661e383cb1451) (q (ReplayFast.packedGroup 6 0x15445334efd85e20bcc4394efb8a2e010277cc5170a1a14845524ef79a3a17842ef8e4a99bf177c26084f88d33337c1a686989deb029471940418a461484432400f801e0102779c18d045e0692778c083009d3bbe1f7845e9ddb056c087404180de01040114eeb88b60452774c0e300ee008a773c3b508b21252772c4cb06ce14ea2bec15d060d15ee2bd806b0af93b8e0f982169db3084c0264ebb89d23aea72bc46907d20ffa643ce5709492c3e22c8110829b053405fc417017d2ba61a98355190d2b9e5728ae906862b9a583ced9160e0d3c5874ee186862b7276cc3491db134f606c8d3d00453b7e26084d69dbb16ec76dc5b5085939b61a98c889a83064432c4b1384523502569c5e11cd90de6589837915a531462348c508d330d5464646978d321a5c66a861f000e02fa76cc3451615140626084d889fb14042d884fc9daf16b42d384189dab17242fa4ed386d214ea768c04b07293b3e2338d489d9b028c2034c479d9a311c2718c4a9d9b139c2728c8e9d97151c6594e199c320a22764c3e70ba2127c35a86cc9d8f14dc29c84f89b5b050c6d64ec584461962761c1ff1d8309dc1704ebf884203ac0664ebd831a3aee11881a69d7315dc26384f89a5b050c6964eb783a6094275ac01b029a188a759c14b0132035c30b4eb187ea3abe18c85bc9d5b0d846d34eab822a04da754c70d0dce14b2753c6e70d853a961f68ea38bc216f2750c1531ca93a7e2a2847f1d3a16a42d2852d1a4217d274ec47f0a8a390c74c43fb8b520fec26a4e3388de38ca74dc3950962103274cc46708fe113a74bc04b0431307614a8c1c9d1f11f474b4e8788de170c7474b438a923a1a59fce9916860dd459f4e9986ee0de45ea4c41979a0a5c6204e9781762ec40718ae09d2b0f243804e939cae1282748c2f70acd16be2d786b307fd3a3e13882f71cd53a36055828e9d1716e414446778dba19da744c09d027130962f8863d02552dbe103820316dd2d6e5ad820518493a061ac844e98a30fa42004c3785ee3a025e1c1e906b231445e1829d186d3a1e25e81e91d0b0d642994e83801e008a740c47b1a0d39fe37386829cfb1b9c2974e7b8e2a17da735c2eb1cd539e6239810507d210043558cf11cef11fc2284e7597e6303c08c8b789ce71b6c38d4e719bb61bf270bce1707fd349e69380bc9cdf168c2d484189cdb031c1f6840d061210a2735c54b03d21c1c33f82ce9cd3327c23e86bf0d9e1282733c49700c20f7a34ac39f06721a541ae4e6587463026274833897df302408c8bee837f06fc0c681a09cc70dd41bd8b749cc3172c2fb4e5f8122054c0364e5d87760d0272dc3f31bc9340e21783ed1a05396625e84d49ac33584228460f89ea06e2020c60f0081395e369870e9cab08fc0364e538132026c58e41eb831e081c0f54e518992177c2de465f80ca018c2bf424d8442093432f81ea9c9f055c0684e4d883a392e1dc83409a67050469980c09c930b6c6724e478a5e391617a81e505bd390e362871f0d861b9c2ad852d1b1f168c2fa4269860a0b646c7426384d2018c131456783d2156c62c4487890e159c2fa4e41809604ea71fc5b505112ef614a8bbc9c7b0f9c2004e3387ce38ca71dc5ef1c7312046af8e37894238d6369871e9c67357c2008e318d5e1c6a717c0a7051538b61f9845e9c57156c2fb4e298dce37ca713c23f060d38961f7840c9c47012c10e4e219c2e101a70fcded070538761c383d89c3702240284e198b72137270bc6b30e1d385623f84670941384e1f7840e9b6f151c6db4df38a8a37ca708c3ef082137360258dcc9c1f042c09c4e0d8ab217d2298c7070dc214c2705c0c71c1317842164e078d5e0ffa702c70d1c071b9c2994e018b6e13626ffc3ed081d37f619684129bf7042c6fcc36908c537de19684dc9beb07cc1724df38ab614c26f8c4c30a7537be1b4845c9bdb1b843514deb8d5a12046f4c6cf093d379e18e840c9bcb042c22f4de388fe114a6f0c17f1bbf0fa46eec6c11bb71abc2004dd9847e0c126ebc3c91bab153c1c04dd38dc21c1a6e8c3bf093d373e20083ff013a0c746e6c13b072a05941df84a49b5f0fbc22e4d2b84ae34aa0bfc4691b5d05de0bf817700d9372e056828c9b9302940954dc78cfe18ca6e2c1f30a79370e26184d89b831c1c137867f05a536fe0f982de9b7b1a9c3614dbb84ea0b7a6dcc26f05a536ce01b80311b6536de01b80351b6136d6056828e9b670f241c04db1897a14ca16ac27105ee0b526d7c3e908a91bc6042806c8c2b35341b8412182aa024c6a140138026006c03881210de2189c30a4121824201026d6c22505f536ae263853a9b530894311865505f52dfe5c484e916fd369e2468da587e611726d1c157021d115e22b81108c2f0a5405e416f8082185c0b74da184ea043a6cfc3f309161172278c14f025a043a0f6c203031e07b2275c4eb09e216f26cec23904c9347618a83130b7918b614e8d1d0c5a06926cdc3ed0819366613982888ceb19d41434d9782be032a6cac4c309ad364e23386fc9b23024425a83da9b1f0c146c6c30704ee0b92666c1611999362e2c0857f098e15026c4c08d005136162b7806c8c8305746c246178c2e19026bec4750be133361238ccc9aeb131c27f41ab852e34bc31681aa9aa30ebc24b4d3d9aa205ba69cc2971a5d34c613782ce99bb) (ReplayFast.packedGroup 6 0x23d27c3cf8707fd3ec60ab81109f5f10147c3c31d09b9237604983e0823f0fa437286e90d5e1b1408f427d816a046c1b281e506ae3ebc7d98f870b8a3de446e85c51f6224ec3fd827d0ffd3de62e28f791f330bc44034f878a8a3d9c7be8df30ab61b94373871d11ee17242fb82f511de23ac7c384bd07d203fc7cc4fb391ea20147d8c2f11b813ebe50288f3139a3d4c7d7851513f13ebe2e28f2915522a2c41983e9014a3eb637e86af1f570c8c2024fa9876e15fa13ecdf30b9212f41f486e504fa1b6a141c6af050610026edce050dfa16a46ed4fa79d3e248208fc17f023e10027d2c5c5173e1ffa05ac35f01693e8e07f82e09f430e2426f4f9f89823e4a7cec54d13f1377e6ef8e029c5317147144f9b996a380a7ccc6db04d60b827c6c4bf1c09323e2428c8e974b172c2ae85f49217244c74f890a94c3298453340b586ca046c18881e506ae3adc18c830b016a17fc7c684dd1f2a17147c98ba49f1b0c2c18c84d706163e344794f97812a099a7c6c5ff016a3e327cac8ed11ea3a7c4754f938bae13e25d2ce29174a3dd617887fb1d3e20124ffca050aba27fa5d2c5c5173e3dd449d8a85154620bc23f8563014a2e927c5c2f11009323e19a8c8e94c315745304f418ab6158c54b4f2d8ab6158c5314a3d88fe120451e4eb1862e17642168eb104ee032a08dc35f0235380e1f48e989bc30ffc20c8343093d33ce492892f07d23a6467983fe8237378408d46158c2a2a726f0c30b1bc1046e185831909ba046a1e9c3d303de01b475081511db60b8230ac47f15150f4e1eb839482370d942fe83d3062e07bc18881e506ae0874024806d0c02046c0b28ea102a20b8476185b5085a18547968e031ebd185647688eb1cd223a208dc35706ca02d41e985fd043a07bc024806d0c0207947c582ff02363cb42e2861504da252c7a087e88237079408d4f8b83de07941708ec304d6046c79686158b8a3d7c30a8b979e8e2e8a30ac5c50c2a1fec40387ff07d2172425e8cef1d3118562e282f1173e3cf208dcf6711e623ac3ef88ef11da185423f8b9f0236047c5cb4e038b8a380c5cf82f10ff639a43fc4e0393c639a44eb4de1842616641ca43d386ca03fc18583191c063e2c1e984d70bfa17140f283571bc227247a38b9e9bc337847c8c8071f1f146c3ff4de18b8a0bc40528b9f1bc2278a1e9cf8b06160c6426b83d3016a0c2c7c6c80313e227e44e689e7014a11fc1918b9c9f1703fc185831903ca0d5c47984d70c293df67a38f448c2b374c7c388e687a70f4c30a4e0386ca03fc185831903ca0d5c01c84dd1efa18047c58f8d0bda0bc47af87fb0ffe380c6f14f8d8b8a2e7c35ec9ed0ffe272435e89e29f173d4c7c4c80313e227344f386bd9bc61af46e44f7d83ca17f47b388f31efa17b47a38f8791d623bc0bf8e03897a380c3614f7d9efa23ca7c2c2e91b713e0e03381889ed33da429a4f819276273a7bfc60114a514d625f85630a693dbe4998b9f1ede14c27becb9f11dd3dee05c841a9ef32e7c49d8aaa9eef28144fc8515140d3dd65cf893b14b93dce15987e89ee327b43ff80a51c66275a4edc9cd13e2200c0528e3313b53dbe2ad89349edb1b9c71dc71d0bed048e47687df11d238cc0918e3a9b8317147aa4a5b8b8a296c6e089909ed709b47b4c6db0dc93d9e2df85c312293d962ae8e609ec7053c0364f358b8a24ea714cf611e6a2e7c3868e2915253d7e7af8f6185e21ff27afc9ed0b8a2e7a699c01b1a653d762cc821c9ccf17c438686870dce399a46ec8dd1e8e2e7c3868e2914b93d6e2a28aaa9eb30af43ea4f57940e0af442a4f55973e24ec4fd4f5385e2200a7a8c5b109b124ee2a2893a9e9f07fc7a6c23504393d2e0b487a49e93236c17687de9e8f239c17887f69e8b24344888f438b822e7a7a0c2f1173d3cfe47a851711dd3cf64fe8f3b8566252a79cc8ef0a3623da79bc23d03fd37062a68dc09c0f381c3724f358a8a151c5494f3185ee35746b485f6974727345cf89c891bb15142a38a5c8fc324343f088dd122217042a384bd05da38125cfc5471e612e565ca8b9f093a2e8a799c2e91b813cc625e8e049e5f0ba417887ec9b8f371c0954c258b860bc40528c249e5b281c795c2b3129d3ca6559854d15513ade120857e9ccf14cc2d584bd05a6237a6e9c8f30a8e23ba49dcdd31be524ce49d89330a8a24d249dc54d0a8e24ea69ec0771a7905be038816e800707140014b6f844a3ada5adcb6f16b5093e040824e99bb0ebc7334ad388662b4a316c22f0c5901ce0e18cdc800b01cc0024eff8a8e3bfa736c34d1cd93a7e2ad8e9e9c87151472141bf802206fa72fc2391cbd185e0a586169bc7119c6f14db38a9e36ca37bc07d0ded3c9e1cf86f48743007c1d04ee782b63b9a587c15b161d3b660438ed89cb3151c72c460f848a183a71ec46f1c793c5e1748f1688af056c22b4f25847a07da78acf1500a13c8e1b883ef1e430c2c2084f1f86e20c5c6f281fc9e3b042c2304f1b82163c6622f85bb05c93c5e01980351b713c5603181f89e270ef4120806c9e230bbc398475b806e1d6c64f87609e1f06741074f0d82163bba785c277054d3c262dc84fe9e0f16ec1554f0584ea0b82781c2031afd3c0635684009dff0c9472c4a379dfe28dc2a7854d145928de77f8aa70aa628da77fc5450a92151c51748a39146))) (q (q (ReplayFast.packedGroup 6 0x58c17f8f3c93373d2c3ff409780da34ac02483d7012d2636219898b815e3c824bdc069060d242e28d89f8884b0fc44848983121607941ab897b084a10e43d0c7a113163de417885211009262e47a852111ed1e866e087a0884b242c212860293070c2c206497b884a3ddc485c36503ca17f4484890b12773ce41788f9092573d4c479490b8c0217f407f83570fde3d0c79080af0616103421989ed121627f2488c48114d9242e4eb89e30b92378c23f83eb0d821afc35c86cf08320d2424f4909865a242a3f7c5fd13f2146c5034425861610923d0cf6f1e8616fc49b4425881a104421e80ae850716fc2e08936823701a406540b586ca0c440f28357016a012c08d82831b9a045409c813702ca02cc0be80ef01ca10943d089cd0fde17144e2890912220ba449d4911931a39a44c54909948239a452a47ef86ae24223d0c04b1b9a045409c8137016605f449587a11306170c0258dcd022a04e404e87e5062207941ab87ef12f60fa4488893b1d3a0ba44be491187d2170c4cd826f1222377c54f8f9f152d266e6ef899a92f7170c4f4897b127533ce2e186fd1c0a1abc25c8fae8fdf170c79a83e90fde3a7467947ef8fde264617489848fdf170c7aa47a19b9a012c3f787a11d5605f44c84dcd80ce07fa3f7cdcd0fdd3d2611f8de982b20c125d1c6bf1bd125ee174897a93570ba44c3492b83ca0d5c47988eb1256012c7a689aa9307178c3014283823607941ab828311ce1f842e2897705d22e8a141c365016a046c30083110fde260c7a487e105053da615e884c8507170c02581e506ae0a0c46f8cf393da33cc4be4f498c021fbc2e189830fc207941ab85fd130e27f4679c2e9173d24962fe88f68fdf012c3d0c35719e6279a08dc0b506ca1e843f7811b124a273c28a89c89e8b0acc4a149478566251a6d8cdcf13c51fbe3f783570236273c4e889c50bfe3a7c4e3411b924a1fbc08d85c503de07941ab8f35135637cc7aa89fb0bda36c279ac9e91e5f145c4f147ef8fde27324c8c2bf0f511fbe08d899103de012c1ab89e711be27c415f87a9009605f43f784b11d870c2c76847ef826e1fbc25b499193ce27341ab899113e237362ff8a069b73101c1ff828507f51e861b280b5023607bc18881e506ae24946dc87a11b9a3cbc4e4804b03ca151c25e85330dd21b9c362871d1d8618044e34ec388fe3a646f18c9f1daa34441f280ff1386158c17a8139026e272c76185dd1b0610b2797c04b06ae26ac46f8dcf1ccf18044f64dcd8bfa27441ab89ab1b9a373e2a38db09b9b17f41ab89910c022a524c8c3e908fe380c36086bf0d5e1b3c4c847a1924a37344e28311050707941ab8dcf0bda278c25e85330dca0a0c1f283e705660afc4e989471c161e826e7c5c503ca0d5c5cf89e29b9b17f44f54db986ca02d44f389cd0c02012c1ab8cf391be27c24c8c4a10802059404e8e408237249408d492b9be623d23f7c3ab07aa1fba08dc11b0bda07bc0f28357132223cc4958cf31b7226ac48689130a2a24526dcc533097a37cc49a4cf3924224a428a892692570d5c2ff890911d626ac29984bd12563e9c49a49ab87d2012c1ab86e50dd21abc362817f01fe04e404e8405063a3b441d589aa94b70b742de49ab827204dc0598093134305d4036499191ce260e300804b06ae24ce47588df11d924be0d884fc8237046c492c32912170c6426b482d812604da08dc04b03ca0d5c7a285c3023620b45cf8f6f11be2386300892a91bf0fa470186c10d7e1abc3678dce905f1b1438f85f4905b0d5c0f285c302360fa40f7804b105a24cc37e87070d5e33c40bf8e0301fe24bc09c8137013a05dc20283ab063a3b42416c3570c0224bc6798e031bbe0c7435f809d0d9e37323f7c10700d9046e4928b9f124102d605a811b0d073cbc7a4411b86ca02d40f2835702361a0c3f7882d0fc217145cf893b14ba20bc46f89a2905b07941ab8f3513d11fbe1b280b502361fbc401868303ca0d5c3f0882d020a36e434286c502fe296c533482d8b8a26ac4c889a107d202942a68fac8fdf0d944f346838b8a1f9479b831103ca0d5c3f088e1173e278c3f7898f103204146dc86830dce14d427e8a588fdf1f84470835703ca17145cf89e30fca3cdc18883e912161fbc137891109fa20b2488c4bf0b963da2485c35703ca17145cf88df12fd23860f2835713ce23844c8881b020a36e434286c51bc63dfa470c9e703ca200c1ab898311bf04140bf8cf51b711f9612081fe82370d9405a87e102351f8e65a817e8fc30c6413ec30b09ad046e0f283570fc2374c2e1870719e2046c5cf8e6711be248408287e28237238449287e5020a05fa05ac36503ca0d5c08d827d016a3e1c7a349099212242c4884f879f023e1c1788f530ff637cc1f482830dc93ece1f48e0305061b027c3c5e911e637cc37286af11d60fa471d88f109823e1a7c5cf9911ed3e067c588f4816b046c0f283571f66171405a8f81127627327c0c5c503ca0d5c7c08a6699bf10d421140b59f6607bc08d8365016a09f40f28fb50a42337a7dcc0a51005337e7d4831106ae28147dc82b319be25427dcc5c513d238ec5004fb7863a137a7dac5c503ca0d5c504893b140d38ee2e585630a6a3ed437382f51c753ed61f484bf0b9614d437286e90db61b141358fa302fd3ece1ab81e5023602d47b388f31276) (ReplayFast.packedGroup 6 0x14c62e18f5286fb048c1ab81e50fc214c42fe8f1f1eb2374c6ed881b0bd617bc3ec8809103206746e786e50dd61b543338e5906fa083a7acc479141e146c50b4f1f824614c46958ddb86d63c7a298c1230fc214c46e98ddb13993d5e2fe89d09bb707941ab89c91e860bbc4404dd38fc224342fe851b122919d61368674945b177c7854899945a15542a98898945b23042ab8a2c9b1b152c2a488948a63374c09185c30fc23c5467181e506220d5c6c68531111a26f440189f905de155c0858139064a1c3c04e8dda8a63170c47e853105de21fc4448f590fad14c65cf8e050a621ffc25c84bf0ab2042c7ab89f69b1b1f7c72d8d8c9eb30c946e7810b02721b9422f809d0d5e0f942024f578a0616cc22f4dd382461f840f283570b863d4c1788dd3111a26f44fc819d0aae00fc7aaccaf041d374e05282f10b860d5c5cf8dd313713d4e43588f311de0bcc5cf4f4d807e1c3c354838299df271c23987f682470d94091480b901633bc4048471102d33be23984791419202e23a846f08ee202a091ccef02463d166958e0b936211e43fb4d2b88ea11dc3fa41238bfa048a22dc45b060d04964e88f4511cd048e091812511ce274415e892b109119de33b82868333066410b825d10b1048e300812291fb15242a389b88247048c09288ed13ea24ac423c2bd109d14462a4854711f9048e092812312563d5c4794123824a33bc24d892b0246201c7ac87de88b7018c12b804f0431048e09285c31a560c446778123138223dc2a480a505e21c3c359831f080d048e49585c30246029417888470a921c3c15e82bf05661acc42087791c7a100442583e51c15048e495883b02460adc469412391ca152413b82e508b6048c28888f09e9715242a38a309e8f022402748f99e320bc4052845b0b8609dc16f82f511f23bd44eb89b30a8e0c947104ddb8d66101a495c25d042d048e13b82df05ea23e447481230902351a47cc5df08463d2c2164855856e20ea092cd2b024a17f442a81e519de14044e68f4706ae23e42e2892b142e376c532492b8b8a0d5c4958ddb139524ae2878a1091f33d9c47c8ddb121d21564958855140d3d2e063844890ab34ac49588f310aa09747ab485599de0af45cb885499e709745cbc1e31de20872495c1251a5624ac0f28cef06ae14045cb854919e6201c287880099e7170c17880a51c0a16a46794b978a02270428789ba908f0af4423492b824a23dc28786e98a0223c2092c1e519de0d5c09285c5172e04940f28d2b19de0d5c7a585ed12560bc43ff87f51b9e0c9437286e90daa1aa477f8383033200e410e825d0fa93d2e09281e51a5633bc1ab8f4b1e8626f419285531f7217147104f4b824a07946958cef06ae3b6e4dc89f90b8a1524702870f0b521acc20080a51f49376e2a48f8c9ba715246ed412586ae34ac67781e51efa170c47288ef0fbe23cc6e983251b9e2e7c37286e90d5e1aa420381250705381e13b8e509b1b239447788e911e60c946e783e71c0d35162408e9299df042c4edc31708bd1af635e80b51f42086a4eac1111b191af630085fd016a34ac18883571e9a0c5c79086bd1e8e239c2e289cd13b627545228a4f14ae257c51f84bd0a8e172413683eb196527562e289d493b7276c0ac815d1db60b924edc2df05c616d40ab842c93ab27144e48d4508fe151c17a870f05c61b1407f84528d7b02d47a68d2b062e0c441ab85c319de276c7a58f530d7a0bd40ac815d05ca16d421689d494db0fa41f38a6c8d7b3d2c17180ff0d793d4e7a586bd01fe0b8c17282f502ba16d42168f530a8e3dc27a9c5c30e1e1c1c3628ca51c06357c4e94f4b9e963d824edc0b51a5624ac4ed4f2184ee0bfc16f49db862e0c4479082f502b2057417285b5085a276a790c30b06ae0b8c07f8eab072a00e47c44cef9a563d3418b80b5062233bc17a815902ba0b942da842d1e4133be2fe835705be09ac47988ed0b8623bc25e88f711d617241f48cef1c053d3605a8f4d05c60b9413b830704ae085a7a6cd2b02213cd62e68d489a8b27144e489d108fe151c6a249d593c227544f684850b9a3cd27a5c2f11f661fea35ec5c3043600e435e85470e1e3094362817f0ff53c8679088ec9e6b151c6a44f218b8623ac4748dd308fe17340918d489d570e1c2cc82189a5702d41b08f19021a34ac10b4ea9897a151c7544b4d969a2d542f98b529d3b3c5c39c4e6980c20442714c38507e210326e0c3ab07c12186292850f10c1024e04b804b0b8e0c2c76883ab06320fc420880a91d36370471484470bca0f842de809305ba04da714c5fd088d370604b804b0b8e0c2c1f88e9b0862180c1e9c04b07e207bc188830b1da20eac1eb806d020e0f4c09b4c8f8ac6323a04bc5e9012d1e862df8e050972135a2f4c32d09bd025e0f283570bd2025c30085ff0f412636242844e812f0d941f880970bd207941ab8f950b8a38a47ba8f548bd30fc42f485c70876262a3f7c5cd090a35222f4c7ef0bd2180a3fcce35093d17a62e383f1087a262a2e3c3f1130510962ed85e6812f10941b285fd0fde260c4c68dc1088e260c4c685e903de07941ab831906160d7c20880ef01d203c404b816305fe0b5c2de85c71e720bc43ff87f90fd21fec25e8dcf07d63daa6e0c4250bfa1fbc4c1898d06ae07947a188ef03de111c185835f082203bc07480f1012e)) (q (ReplayFast.packedGroup 6 0x141e786883d07de14742838e0710011476786883d11fa09dc2e2831107de0d5c17887071d523d0c65285590ac6079416f82f51abe147445984fd03620a84704884a91670c6475289d8907b23f42e283ef06ae1ffc17887070dc2193408fce0713ed00f608f89cd0bfa00f240bc2770bb616f240ac47f104102d605a846708da205a05aca4508e6205201ec11f007a0d5c41e8601138a271c233847f116602d428088811396152c41048b386ae26c42a485011042272a41ec601023e20f401e83571166151c25e89c513a2271c23f8821139624cc2ac88fe926714b46908ed491ff047c18882b3057a250c497884891bf097410e48b3823e272241ec11f11cd20863268d2106491f7e2aa86a4899f0c5c26741eb83d61f7a401c2f11005121e23b84868d7b0acc4a644d1936a26cc64789ba899f3ac421b8422823f18043f0803d023e27e41ab830b13ce27c4479847f0d7a133c2688c328e670274143411f8bfa047a243c46908de20821ffc7190649047e300811e870711a423789e0823f1f8408f43258ac6172c2fa41e7836228b208fc325023e170c01e835703ce0e0c234848711220ffc4fa44878a36121a35ec4690b86380c7d98cb4890f11a42e189ed11120ffe7018fb30a9632d21c1c9eb0a36278a0f3c83d11d621ac47788f70e6a1ccc47685c91c0611fc6ef86c30d8a1afc373871f0d9e373c2438d110942127c0f380df00fe34b2192c03d07060c941ff89f508de02d635e80b5108f012c10d43ff807a0ffc423846913c1211e1ff86bd016a3a5c12e884687ff00f41ab846f0d7a02d40258e9711be09747b4432586ae0dc41d583b7064a27d44fe89eb1c061b0436186d50dce373c0f289c103323bfa192c6b107fe27841f489ed064a26da1ffc5c307fe3ecc70186c511fa1c3a1ffc9e30a3a166c12e884c870700f41c183ff107b11a4237891e87ff00f41ab86bd009624ca1c1c35706e20eac1db86b1070624dc48283ff12511ac6234847508de28721ffc3e906490e0e477838307d20c9447243838a3a166c12e883c864b151c19283ff0d621a9c37383831b9e00e40f2821a823f00f408f83570c0223cc4f880a508ee377c4f3417f81fe0b8a08fc477022e23fc35e811f05e2170c01e8357116605fc2fe85010c0222442a5870719e21b843268a991c062a220bfc8b308ee045c47f86bd023e00f4300835705e2029423b85c30bfa34ac2a38b9f0dfa1c1c0f28ce919e236340ce828704d60b9407f817f13d5363645b8e03117934ae2e18a95118a2a1c2a58f9a916700f423b811f11fe045c35e851b0fc20d5c45949d583ca24b613b82e51e420442491c54b111122ce17880a508ee170c3008f3b04ee22cc2a5870719e2248c0f282e501fe05fc4f1492388ee170c17887070dc2029408b8f5f1bbe36c2459c8b31bbe22e247fc03d023e045c1b8806900d61444185831911fd245615e885091ff0d5c26b82f108ee07947a181171db523ee2ec85bc823f047c49248e184d60b9208fc51b023d14460888914823f11dc08b85c3007a0d5c08f86bd03d614443838cf10dc2238428086010c9a248c701892c8a23152c435411f86ae045c1b8806b00d2144423b88fb11d623bc28088f1023e193247dc30b06320d5c26b85c30e0e33c4470c9211c062382288c1110b86152428888fb0a0223fc71d81e5122b27541714901890217d22e9c26d0ba61bb201ec365007923e628d89c891271b4c35d86b30b9a0f9c2408de090ff0b8411f81f890e309dc437c5df055521b603381809013170c70b480385de1f5a3fbc46f0ff91f662f18f388ceb19d44b94531833a0c8c72c438181fe0bd4173437d8bfa27f2130c26104b201b2091cce31e1500f601e837d02463c6c70541239e3634aa01ec37d1e3600f43fb803d139a00f40918357070214042fe85310b8a0bc43ec854b0e1a1b9c32689ca8fb3224c45085490fb114c64378531121e3d9c17987d8870300f40918357100621b42e282f106ae1bac438870f0d5217c4333887f033a3aa42ac88f9007e0e0410883bf101123e62fe8a1690ff17f452f48718bfa229a436c5fd1229200e3758803110216fc178870f0d5217c433389b1007e0e041df89c9033a3aa41088559101309242cd48038a36243201ec37d1e3600f4401812306fa3c6c01e87df101214042e183570fae0bbc2a5870d0dce1934400480982460df478d803d0fbe0d5c78d886d05de1fd440487fe90db3c6c3eb4809864a15242e1870f0dfa2e7c35486d50706081c77f403d86fa048c01e8809111a3c644de80ff0aae00fc612481b862e3aba404c5c306ae2404438855705e600fc38786a9063e0e0a01ec7e100791f6638686e70c9900f601e837d02460c443ec88090dd617f478c80ff184a00fc4e048098bfa22423ecc6eb0fb2170c17882b30bc61c3437383570c023c6407f8c25007e19344dd89b711f225023ecc5c305e21bac37e86d50e1e1acc052887f11123bfc26984068dd7151c6c6403d824600f429885c310d60bcc38786a906ae239401f8fb70705193625f85630a5914c62a5854910d900f601e81230a6214442e183570e1e1aa42fe8937120a21cc192803f070514c62fe8efc807b048c1ab85310a220b2447788e5007a07ae179886a807b0c942e1870f0dfa3aa435486d5045a0e0c77f803f007a063c0f5851d0c99) (ReplayFast.packedGroup 6 0x2e9278cc3eb08fa339a786c5fd111d3c2e18e8e569c4f0b9471382e09dff119c4e24edb84ee1f62761c5fd13e53ac623a8a26898b131426c4eaf8ab6173c2fa4eab8ab63a9635287190be93a6623d849e9417028c62848e183ca2382358c6b114153a561f48ca69d1f04d409c808500a128361f48caa94172834238846714152836506846b148939de1f48e769d130c0c47b48a3914615142a588a490ab21544694e698652137a733ce3b1c8f254c15788589c770af415988409c530ed424b4ba387ce202246bc46711ad249e185846291af35b423e8ba28f17246c493878b1d1e235a43fc40d10fe104270bc4ff09f206bc2bf4e0b84ea372a64bc3cb0ab6325c48bc48108fe245a704c4c509b938160a981349bc322dc6b688b09bbf303c63e849d1905374e6e982b1057621026e9c78d055e1de208dc31106e2046c216464d8c9a374c4a94ddb826a04e404281889ba70ac43d64db181120f823d1c94905621e8a6c6c4711d29351e1ac8e9e9a77006c69d47f98b9a1fe42fa4d2b8656137a37fc70f09021bfa648c359192112fe25f85631c8e398247fc8ff0a961514468417f83ca05fa68bc5b71bed32e624087f91da932461e28c90991f12044e94c338bb610f42f34b9f87620f82538c3ed08621032524c9f505662522516c06702c233aa50ec2f511f91346233870719e21c34373847f1bc63a6407f85a90b4a14cc6a481e509a1115607f8454931b0fac4c649e1887a332a091c2770245104e21e84129223171437e870d19d2198c143820f00723a22485c437199524162dd87d88e2b0bbc38a48ff9566154446748fd84ee176c09148cd88de119c52448c18902345a400c6b90d811ff63fe85510a9a23023fecaa70aaa23323f0c0cb08591e86177888c882702a4209403d8bfa00f22e3c169024d144616d82a6807b00f4503803d0fc2242a01ec5fd00790666177888a812f0bbc0ce88fe812711fc488403d8c020664049830b06320c5c1b883b7012e0c441ab803d12522414498854908fe208449c8edf1c0e13e449b88d90b6a177448e8c9f0d861b14373871f1b9e3914683403d8332025c049830b06320c5c1b883b7062200f41ab85110b8e104405488011e9627ac3fe87a0900320042a489c0902b20542358467145120565418471143d20061ab850113d61e864fa8815140514460cc809306e21714034806b012e0d5c496851103ca3e643f08f431e9627ac5188a9511fa11fc3d043d385de1f72049c09711ee00f41f8809310023b0c01e830b1c523aac20883d310ff02a42234801807a025c0cc83f11001048e09182de90030c0c2e283570fc227f42a384bd10fe1bf43838cf113d627d4400873313670674448487f93d6119c4fa430385de2242049c03d012e06641ab892d10fe151c18180931f3224b42e2870719e227ac4fa847f1d32378c2d280ff09a23522181c92d100617142a386a50d9e26cc185892d13d627d418183951aaa01340318e6913ab0c1c6754303877e0c0a4d9c357125a200c4ea8f429317021c026492f890a11fc539492d925a2a0c236882a925b119c239882490ff025c3f089fc8ffb13e42ee84468fb321fc1724097812e1f843ec464d85660afc3c640978c02146c0cc864d06160c6418b8097007a1ff420880a9057e135c3d24915878a127a400c5ad1d311ff61ab87fd0ffe1fec3fa850108fe152441088008c9b146c32649098b5a1cca326c601007a025c0cc892d125e193404989091d2e097448a464d8b7e0d5c3f089e313da2224459847f05de1c1c6a38cf105ea378c74c80ff0b521934171492f8fc21ffa496c92d08ce278c280850f13c924b63f089ec91fb1444326c1e51c09025e28d809689a30bd4171409783320c4401e809706e2180408b806900d614440f2864d06160c5c17885bf06ae13444f689e3137223f423f8e050f4316a465c44d183ca19341db82f1022e0d5c280898b081a10cc3d0854909a11936236847908e6180450e4097822e00f43268601125e025c2f4892d1e75260e2428a70926716e416f492f88da11cc4f0464d8c0224cc18883570fc222cc2df82f10e1a1b9c32686a50e3224bc76a89ed08fe278a497c55913ee0af479d892f10a124ce23687e113c523fe37e873399d21b54143873309a9141e1f7898288b7141c4fa41998fc200f478688ff100e23fc0cc847308b5066601e8f0d033223fc47b8933100e3c341f785470c02200c2e289f51122067437e870f0daa1b4c72c831d069e1034643849f02d212043d6843313bd24ce4fe88ff807a3c347c788ff08e6146c7334923857e1e9247fc199007a1f6478688031166146c73385bf0e0e329428789f71e76149413b85df057e21443d281b1054e21c417a80c71abe275a459c547124520f615c88d28e670c7404e84108a0f11cc403445b8c0227d20ccc365007a18041f78f0d06ae3ce42e2845b1e9614744fe8807097a0bc470286fd1d52079467486d50ac606645018e590a0e0c744a9841104da1cca28ec51d102611c4415451d88f211cc514450787de381a22dcf39007a180478685070a3a00f47868f3b07de117c0868f7306ae171418882f11d523d0c2ac856303ca116c16f85b50b7213e435e45078c023c34283851d8a3a26dc23c87fc8a3b11c423987f48a0f0d5c78685c50c020fbc41e85071ec23aa42b18e0713dd)))) (q (q (ReplayFast.packedGroup 6 0x233644184670896039408f88e119a6170447b83030dfa1c1c678847f0cce079446680ff1bc2329c0ce83e50b522422466c5c10d4a1c6417082f50fde17e445885a7119922a608f88f69107047c3ec810b13d51b5e1f586d68a6333e453e412385ea048a072c4c5023e27f407284d1823e27d20bfc26d0b9e1b6a072c11f1122039408f88a919a62384298826b04ee281c23789eb0b823a243838cf11cee03fc1f484bd196613440bf85cf0a56233446c4531823e281c08f88a911c2334c0728e890b8211bc383870d0dba33c43ec80ff1cee14c449440e599a623ac08585bb0b6a09dc5168de508c6123c4ea806311060d941888e8f00a204dc07780e491fb178468a48eb82161f62470c5550a8e233a46ac55b1d5e348429748a9823e2742442c94711d52006040858d044e352a376c1e50ab214ba36bc5d5017611f440084508ce736f41bf411f823e131444289ec87fb12f42e083e70dda1b5c3398e5907fa0a1a446c5cd07d612146b085f8910b047c2fe851713e5220e0c48f728ffb03fc09a47a9886237fa36cce370bf1047e26286d9023e1c562fe89fa823f1b6408f8e5b098a27e44dc8d4713c51b66262811f0a2e1b6423385c10dd611fc3d486a50d9e245438a47a98a2e334c3d482ef1e191ea62fe88f48e3717f445747158bfa26fa36cce5b0a2e17f44f4466788fe119c16f82e505ea03fc6a485a5194d07761e48c86823f13142fe866713f6199c26285fd059a077472d86d913f2278c477847f0ab6119c2e28f7f0d4a05fc38c89c91d5e2e941f6811f12951b6633384c50bfa0b340ee8e5b1a121b620bfc47f0b861a940bf87191b1d1b667be827513c6272423f83cb093e3ce43674667898a17f416681dd1cb6145c4f48cd30db233e423385c10bfa23d4502888f139e0bbc0ce84bd02fe17c438684d10a56199c36e8357041e396401c831d07251b666698e5b0bfa131416681dd0a2e27a423385c10f5623d4502888f05de067438686fd0dba1abc72c831d14e2282c4e74413886e179a0bfc47f08ce1a94383871919e21b842fd8e770a5e0bd40bf42cd8ffa15142a58547118507762fe84c5059a27ec16684c51cb617f40ee80ff08263414049888913c623bc47e85c50e35104e04989d70f52278a166c1dd01fe17f472d88a91a0a170420988f513ba223c4f482ef0599104e58c841311062214470888c88272c642e0871508de119c4e289e711aa23ac2098719033a0c7436c8e588e2b2c6438a88fd0e0e33c46b68ca71cee0f9460c89c291fb0bbc47488f311c317346b6855b105d1c5646a871511d522a60ee80ff1cb617f428b88a891ab274c4f385cd0ab617d2454cb1913ba27a43d583eb1ada1b0436286b90e3e339c6af8a1d12a11ea62e683eb1ada1b0436286b90e3e357c2fa82f50ab623f44a78ce70f510b362338cb51ad907762fe84c5059a3e242628e5b0bfa0b340ee8d0511de17147bf871b812627e44eb89fb13c617342ad84671d490b362fe84c51f0e3b6c72d849103ba0b342fe871b05ea0b8417185bb04d607940fc8241183222a2466c19d122122a62e08b19115221d4441888f110a22342e788e091530bbc0ce8911186a23342ad8a4a8e37396c0ee82cd0bfa1c6a3d0c47f11511c6e2e08b1917c21c6c3d089e7129e119c2e78d488e372c642e084bd0ab617ec38c871b0dc63e340f282e50b7609ac46a8875110622142e783eb0db523562e082ef033a1a94399846f1dfd0b3676d8d05122e17f416682f505c209ac46a85c111d623cc46988f511d2238625e8eaf07d639ca166cd05122e17f416688f291ab17342e788d4859b12f42e088eb11a623d447485cf1a0e156c1f587190dc60b344708f8c983302a43c5c43d081d07762fe84c503ba3e2426281dd1cb61f6413b827511de1e2c79a41dd8bfa13147c381dc8f170bd41718ceb19c608d4031806703123e3c09b41dd8f161f6413b85fd03ba019c03082650052078c6e947b788fe12043db4be19632277444789e90b9a0bbc76741dd93aa018c0148be105c6338c11a81dc97c3090c11c81dc963311fc647478b8fb209d472d84910bfa1e2c17a82e319d60904031806b07c2325c479478b9cb61f6413a88f3122e09dc06784910bfa3e444ea8063031200a43c5855b0bf61c643718f8d03ca0b8c12182470472312c5fe8be11632306463381c101c61c427c8c8f30922019c030806907c215fc64bcc9711e93e3e6c381dc9e6b23bc2e28f7f13c6024c2338f3483bb07746e94f6d9eda3e3625e852e9e6b3cd44eb4f7f85de222272dc10b1efe3e342ec8e5b07e6123c23187d9062209d413b830b13aa3a3c53880630166014421b813701cb03942144f8d821624145164f7f82163dfc1f9836508c53dfe1fb8f7e945b042c6f28463145a38a27c4c7fd0a8a152c4614f878a8e1ff27bfc10b08c637941b08a2d092d292e237846714953df62378467148d3a561918e569cfb1c3425e8e7c9003200420d48999e423a52375c6eb11313de62138429077212527bac3c706fd3dce05981349ee309140d94f6f8baa106a7b5c065092d3da603483da9ec30adc3c64c9f9002327a79cc6ad1e7231427afc3b506e13d6623f83e908de09d47ac86c10e3639dc68880ff05ea3c127acc6af1e7210027a9ccf108a137ae6f58ce09e7302741454f218d821abc72b4f1f8902) (q (ReplayFast.packedGroup 6 0x36aa4c0c98105ee25327f4c3ad0681306e0e981cd038e306a6bac57f1aea16027f3c51f15553f96123857e9fc719143374adf81b6038c56f4bab82862eaa7f0c06100d20f727efc27105a1346601a80331691093e1138d19049d1c2e5938b210e162c927eec2790e1119c60a086709fb7050406d86718ce202f268dc0350442080c68d4fd9844209425d9c293176523b615788ec997f057c65f4fd7847a06ca6b1cd6301953f56046823704cd376e6ed815102693f4e04581889fa3361c0ec45f58abe120c2fa4fcf92820acc4724fcd89920cfc27f4fcb8b6e0c642314fc9898e13ea7e3c36f08b93f1665081da9f871b3c38c849f0b1217d267accf508a139f62e08e7c9f832aa451cc55314713efe09083ad08453ef60fa81ef01c9350e04781611a853eee11e806c9ac3023c2538d609f7314dc75b4fb781120e1c0274fb5898e37127d9c1051ad93ebe13782e905a13eb61f384189f4f1a041674bbf852a0a4c5df4fa588ee101a7c6cdc503e624ca6a3c4f51a8d093e113824e9007012c1c944878a8e3e3205ac487016907ae40181ea9f4714dc3f24db388e236ca141c5c50505188600d86209b53050c6d4469780361a5a779c2931de52dbe11286230c0e2dba3efc5c10fbd3e8624f8e350bf13e6e12e81e29f2b17043524f918876103a7c7c47f1a0d39b603380690afd140e29e8f250a05237e02588de962339b45888b0c9f130afc4784a4988de37aa46cc08300a1135e19584d68ccf2924476464d91b219343334f878b7216c41544f8389e616f27b9c0f103c10c160b083049ed3321c09d4f678bbe13fa7b0c1ff04353d767ae83909eb316641c84f5380c63e0a541c14f022928f64978a3d15053cee0a981329e7329942b18a6891fb09dc47e4f358436087412b81fe9e670f1437f42c18582210415c877885830b047b04f2b948a1122790cf211c053136195841187e21042611c56d0a792dc65b88a5708e2285a5b8c46f08ea28a25b4c16105c1221e4438c4d16e2081c6134887910e080c1048b68910f2d741028c229103220423788869e471a2c6a884609e1b11bc23889b09dff029c0c44edb862213f2751c3f31d453abe11a823b0a793a9e0308f689d1f055c0664e8b82ae032a73bccf11bc509f6261827c9a630ba46984e73847e07fa72dc0ad08220a2e2dd828a9cb30aac153815d01991efe2fc8d070f7d391e2e28f669c7738a42314583848e160a71bc2eb1ab937861b2838c800703740014b11868a2c426eac48f0212117a422c8451081372e62d8c2f040631526dece8b09b1363e2a0857103ed35861d783da908b0bdc4224d47848a06d2690c12f026203f2537c47114dd33ae4c382f712a529be1e284a4947b120453747b9947a1ee2673c94f0ac62532671c9ad0ac626a265ac10902ea04d22fdc5fb1cc22a2423f8a989957012c1c84a45814e0a3a51fc5c51e651efe2e589708f7328fc2428a448f6f1edc3df84850f710ad64a98859056a1eb264bc97705ee250a34ac44d0d29323e084846295eb07540e981c715e920ee6e9883a8b5317242d44c8780ca01a40c44c6782aa125a4d0c17b1341312e09b80ef027130d60aa815b026d2f8615e885697ab0f145ea47ef88d61fba5e8c3c71ba9215642a8bd097ab0c7c6454bd19c8e23da56cc1f3108d29f626181f304fb09f42a048559c762152525c3f71bc928b62ee84fa943b2f5456c834b17a1282e2148d9708452756085846293a71c2420649b3815224a24a3c3f112730c9c206492987e2103a491c06300c20c1a488c8cb033a24e2479c9b311ed23ae2848ab0919f08e418348cd91a2067449e48a98a2e282233acf530e0d16a62e685cf12c914c62ff80e489a3142450043ff8b9a12141f58d610be90f561ea83cf00d9047e7538caa81cb131407289ed023e039426289f882471a941ff411f823e039426284d101ca131433a85a9023e0394262812319f214c433bc92311dd14c66e581238b52047c07284c511d614c41c488b30bc216fc44488ef13c60bbc2e4847f024635222d4c0e5098a16a433ac46711d6278a2d4c4c5116623ac08f85bf01ca13142d48dcb023e039426288eb116616fc29885a991de3dfc4eb89e316322332298c9c91eb2278a268c27704ea0e2679d88ee823f039408f8303898a27f2072c30301ca134413b811f14910c0e07284d104ea23b2072c4d1060619dc07282771e55039633b80e50606134413b826b0b76170408f88e112e6233c17785cf07122a2c233847f1a92025c37e8295056216a435c87d1083614c21c4c303023e233c177819d11c2039426882770b7617040858a2d1bca118c2468389013a19d423883651471039633b84d104ee03941818f2a8cef1344181827511e514b60ce82ef0cee396208dcf5f0235025e2e080968607146c18145118a5a3a9c229430381ca0c0c67c84d104ee047c32685108e67014409b4303823e224408f85110606039425e854709a209ac2dd85c1033a1ccc37e846713d613442dd8a2c8713104409c83891e45144626882751151134628d851109a124262ee84c90b7923361f5870f0fde1b1417a8fa308a1220e1938410907b336c20d47fd8ffa35b2333c83d0f11144628d88cd1106119c08f88e119a6170448485e10fb223dc181870f0d8a199c6718510921303944668cf9023e334c46cc64d11ed) (ReplayFast.packedGroup 6 0x2cd20b6c00d000e40c409e863f0cd2008c56587d903ae2c7c5938b2100fa05cc24d816d19422c940c9c221040635ba0b6d031000e075c59387d9163e01f40648b3700ce138427a84f3165a05b437b82531fb22ca41008b2502ba05640b081f91d8e2c6c58e8b350a4e2cbc20b869482db01a403085850b224112064c2270459003600680779596008e1a9834d16560c24596400d800e06c41489031027a1f640eb800d163e2c8458d814d166e008c07b80770c5e34bc0608b1d082a056472e8b29047a2cb203bc007029a2cdc593807d164206c414890310caa181c03b8b2902da36b47818b2505923c9203bcb2700d20bfc66885830b0a149c129870b04023392011c13d00461054060862f0cfa0b1c28787a680472c9c0348023163a056c59a879f082e0d0459640238fb22c7c03e809b1a5e19c4317849b0cfa0b1c2f18447166500360038d0f03620a443ec8b1f03ae2c9c03e8b21206204f40ae8157053e0a8c06480c316522c7409987230f121e7c3b68d1d0e4a1e9c1128b2d066e34946d4819303360032003c00700332edc5654007800e054458f80e31ae6001c0a88b1f00ee40c403380230c2219140d9800702a22c7c0af8b35206204f406480c30ef612040b94007976e00640038b1a80332c7c0a98b2902aa2cd433c904c800f001c33c8b36800f2b2c0e78d7301b240c40ea8077027a006401180071a4d006643a8019206204f403b81d50e0a1bcc58e823302b22ca26b9c0111641351e11e8b209a37074c59346f9963605740af86f88cf3351c5968679176f0184015487581c62c7c0a8868981ba2c6a0e7c3a7074635ca0a6c1bb039e054c0a68b1e839f06ec5948233039e1f640eb8b1f164e036c2c5807d052a0944336862b1a5e2c742f98874839f2b2c06e8b29039e2c7c0aa8bb6829b05640b08b1d166a00cc64d8acb029a1a245904c9b8752075c59382270b1601f464d8eb483ab0a4403381b2839f2b2c0ea8b29052a073c59b8acb00ee04f459080110e0a008c58e860b02b6189c59a8fc9082a105c8108b2c90eb056c59a41cf959601dc0e78b1d02b61be65db8b28839f2ca45658b210022073c14a8704845b162c128414d80d201845658059045a08cc5928b291d4205740ac8161163e2c6c7298b3501b22c8400881cf0046182c313814d208e2cb2364c35516611a260a98161163e1be459a4679869a2b2a316c08d0d910cce0c684e7035108f611e828d86922cc205ec007017908f614a87d9163e036c0a0823d164606340de822f034a18b432b8b1d19aa030420a8417166a056c816423d852a1f6458f82f5017233040dd81d7164e05b419985b91f0e0a3443a88d304060674592894b047a370c0fc416d80fa089414a80db0282080410a8d7f03ca19b4334866f0c5619e434486451a5e0b0c17d817302da0a047c284731b8d0cce0dd829501b61364199894b0a2e146c37b82c70cf619ba199c07d03760a5417a8141017206c41998b251e4a0b2413b8dad055218742ed866f1df21bda199c01f0406346c199888aa09f0d3c598504d8be62cda825c23b03b541261a78b2aa08f0d4c1848b2aa08b0f8459842a18282050c58d82a11651410e0a28b3520722cca820c65719aa0a5c060503f811a01b2348c29105421a4458d503d894e2cca81dc143044a186a6b9c623165908a61118229164e35cc5925039827a050458d80eb083e033281bc2a1164540d61de857ea06740bc58d5031839a2c826a0cacb0fb3062c59946c983ae00aa348c0db1a5d196601a8d408ad700d401b8b25165e0eac72a400980fa051400441fb83f62c94589865b0d2215ac295862386222cba0fdc3b902c208fc72a82db01162c7c0a08b1b1b4623940fb40098b1613940e182230c4600d40198009164a2c7403981a705b608fc100865b03f61a44293856a8c47088c00e86590c46352c0c886c904022c942b58e4919ca149c16b87d8a05f03ac599502d875e129c24b502b837a2c82814c5f31651409e2c4858b16622c9c11c8d76a04b10845994bb78be62cd2472c04502751e6e3cd88e5057e27022fdc5f70b9217ea46dd01f05d6236a5d7c94b05ee25fa59ec87505ee21e2575caeb01ba2eba59cc94905ee25f2102c205040e080c59e4205967208145db502393a2201c05288f6a04313d472e501f85de0ba443c4fc981b2030204cc0990c411be61d486f8988315b47e44aef839a07545774bbf977e31026eec2e502b20b7a227c3e91bba113a80ec5530d4938c67188e56a0370d3c6465019887e10dc24841dd88e2077280bc3591e853aa62e08ea8a02b17f413250018b6a16e427c4ae983620782228d0010e31040e1a68ae882030fac228400d8202040c0064f098b6a3c22809c1b109fe16e415350118362403e12e81daa01b086c6a7821ca0170fdc776482b903a11bc415500988e611bc40c500783e63b8c802c21b2007021c027500185e611cc352491b8796246a1c5c38b009d3ffe0dc81d8849f021c09d40818102093a288c54906b211ac2884ffd8b9e0bdc1768e7a9ff7131c29e4ff984b608727fbc3ef1ddb118c776845c9feb0cc4676432d865a103278ec3691e392da60ad8b689fe717840638428907b173441e85f89fe30f9c2e68d5f090220f2676cce107ce33b27f7c2f704e20b3a740c3eb1d013fb62ad852e9847131c6114feb8ada))) (q (q (ReplayFast.packedGroup 6 0x4542258459165e0e8c37a4023800e008c593808d00be01ec598819b166e015c1d68d77047209641f08b290be640f459a40578376008c5938b2103ae2c8c003805f00f62cc40cd8b3709ca3af432b861d00ae016404687d900e6353c81f8b2504722ca4149800b05f62c74164813b021d01ce59681bb00462c9c59081d71646001c02f807b1662066c59b84e51d7a196c34d83ab075e2cbc59a8e650742105458d80bd0199017e0118b2703ae2c8c02f81a904622cc459b81a50441017e0038023164e017c59b819b034a08a202fc00700462c9c02f903f072e075c591801d164206ec3ec8b1f09ca3af46a980732086187a039cb2309ca156401b8749165e0ecc27e405f80462c9c0eb8b2303761f6458f821f047608e411a8b3716522c942728143039e1962011c0bf166e162c02f8b31011e001c01183ad00da087c0a6824903762c840398b231f7606bc5928215051a00d410181ed0e5e352c2b2888a80e7162c10f814d0fb22c7c272818d034e01cc6a982030cda2c9437b823f165102fe02f8b31011e001c01183ad00da092412281da8047017c598808f029a06ec3ec8b1f000e2cb405f802301922cdc1d8806d048a09041238b23164a2ca401a81911626050c7628657073e0e943228b2f166a05c408b8b0f1a6e2c72064c02300be2cc40dd87d9163e162c1138cbd01a6030459a814505463f8c14e402380be2cc459680bf0936008c0698cbc817f023c00384e709c62c8c59b82451ab5008e59680231636017c598808f0376001c06480bf006a00dc3a48b25165e0eac0368fbb048213f2064c3a501822cd205fc7d9163e02fc5948225003e023c0a6903b0cd20a8c0648585173e2cda05fc01f011e05343ec8b1f000e15ac3208b370b16089c1d382a30cd619a434e861b028a04fc59a8b1d197e0ebc773844b1caa2cbc7938b24804702fc0118b28817f017c598824903b6001c047856b03761f6458f82431a8601b459a83b119362cda02fc1bb0fb22c7c05f8b23047a2c6c0a080db044216440a687d9163e017c0b986430c8e18ac3038fd90dee094c0648b251652080459b8ca91c921a4458e405f8fb22c7c24e805f166908f6817823d044102fe00380bf16360d245968ebf16650a8e0a68250817f08843ec8b1f0282088c00e8591029a06ec05f868d053f0e64311429d829a05ca146c7d920862c7a11ec007204a0332117c29f0371066e04a819a845b13bc27b85bc84532cc4110c349165907e62768f82835308c459b8007076208a200dc01b003a40dc58d41a58776001c11d903e817b2c8c0c68b2d1d76196c34d81a5017a2cd420b9032817b2c8c596818d1d76195c66a8d53074e08c4069801d0fb22c7c0608b3100f62ccc07590391636187c14b80bc834b0e9c604419b8476356a0c9cebd164103061d7808f1666129c1f0805f165a001c03680c1166e138c0c98b271a3e096459184fd038e214a0c9c05f165a030459b84e3074e0ebc047800700da087c59984a70fb22c7c81c807d092e105420f8b1b0d2e0ce2060c3af011e001c0368b33094e1f6458f903900be2cb4122824116462c9424b902b09ce2c4c20a841f20822c6a02fc3091656413c188830916660e4c6b04019800e087c113903f164d001e09e800716460064598807b03362b2c3ec8b1f00be2cd40af816102b62c6c5948b1d1ca608bc14e8033018218841e086708183066c0c9405f83362b2c030805f01a600a202fc0191662066c56587d9163e12741cd807b000e2c8c00e813d00be2c6c0ae815716522c7411780330c09017e00c8b310736066c56587d9163e01ec0608b2d000e2c8c03481a502b22ca4117829d00be13841a08311082a2cbc01b8d32834b001c591819b15962c840c68b1d00322cc43ec8b1f093a0e6c0608b2d027a01a414b8d39037a18bc3188d230d9606a4270834106221054597844d0911066e00c86c880bf001c5918019166201ec0cd813d045e0a7402f81bb176d066e0608b2d017f00dc311407b80f601fc05f40c180320a32011cd47166500660038b23038e03040038b2300322c6c0ae8b291de62c8200cc01900462b2c3ec8061017203dc01440198182006459380231596001c591806900c22c84779818d1652057458d8297034a06a4199823109c22cb459b83410b2e35e41f040c180462b2c3ec8b1f000e2c8c09e80690cae335433d861d03f22c6c06d819b1a720a5c59a8b1d0182056420a841716520a94596822f05f60d0416182c9062617cc13d827909d62cda0fccb3300462b2c03080eb0051006600380190492076a0cdc16103362ca200cc023003107562cb83e0801b131c29b84fa800f001c0068b1f0fb205443448aca801b001c00681939596034c0308028801b038c003c007001a2c9c0eb807682db01a403083e0801b00340a6c07d00f202fe6a08b1e801b05b4313813d032619bc322802315961f6458f8b2102e602fc0068b2c817f126c3ec8b1f027a01a403080bf1652066c59a849d029a2cc42c283e08337057c0ad8b1b1ca6185a0a6c01f074a2dbc5998725047a03ac58d400d800e00340cd84f5166e053437c419b80ce06e20c9c1930492078c003419382da189c006903100ce1f6458f8b2101922cdc0c98b2519522cb400f80bf165235fc10081f90a6e2cbc01b839f207502fe09e815d02b2058458d8e53017e) (ReplayFast.packedGroup 6 0x7da27bc5d509ed144e43285130a3e2a92432c8650a12219a480c5b90b6a13fc7b89000848314ec2a0824103ed23ae1e883d700d9239e1888df090d316242c88c6490c7145c4d747bf922e1efc48f404190d2146c020852510c521a677d8fe710d123862f98c7c80272df45ec8c1500262e7246dc061019523561a2901a912727a44f9847d13b922360188037169d026e0198d3a80fb026c03e8fda9117041444648858b82170c52f488385ee261243acc83082e31d2425c94513be0adc425486d87ee16f2430c94b13fa0adc428482b8faa1fa415b880685432cfc1508b4106f62f72414c1cb1dd1204627a871f1e3d0afe2ed8412829701ec1db8dc4829328243d582bf11e905060a481470282052c5f14149902204fc0a48bac90232eac5d3480181ba035c56a47f79722038456b47ed83e608623eccf4115351b26364881108e6289a3ebca11064628aa3dfc48512311e7e01e8dae8f270a5c60e477b8056018c0d9442787e6109a2c5cc950b1631823b6c66902251cb604a83e08e5700d40188b648e4716d42dc84fa8e3701341c8470b8e1628c42ab88c48e1715542a9889c8df32384462854b15511bde366849e865b345c19646f58b9611fc2fc46f38d021afc16885ad194d01d6184840c808701d402146ef83ca3fea365c51b10a112b62bc8daa892711dc08283e919ea3f7a1ccc06f1d050dde256849280870ddc1cc804289270fb4249840c8d9311c423c88288d371a6c602858b182d1a6e2c88589180d1a5e2e185c511cd1a5667784770fed0aee42b88f505761eaa348c54513f11a364fd854714091a267e789c08cfb23bc3d282bb10a1107e20f8da31c5919e633b89fc8ce716e42da8f370fca13ea338c3eb090a1062337c2f71abd19b617b8d06831b11f41e2818c824f0bc4093466b8b9a2402227c469089d19a61b2900a8cb715147f6462785de189a311c4770c45075604a81d4835317740d4465981e200a232bc20111b519560eb8fd48ca7039c6b1464f8bba3f3211ec3b71f7104b6096823c8c8f00c468c415782ae04521c5c0890715025e2aa809687fb17bc1fe45af8b8616ba321cd110f7d19062a38f6c8c7f0e7440046318a8a2352267c311099d18be23b8c2482ff17140bf46278aaa3c3a311c2f11b9118862388dd68c3f146c4304085810a013a30ec88513d5185e2d98f068c0b02ac0a2459788e240722c1c3111b5d15ae1ec8ac48acb12047d0452f8e0e19fc7ef44f789020bdc6a4419387ca3dec0c9418382aa060a27ac46f112513ce2ec85e689df170c73844ed8876333a275c46d020a19d2253c311071912262ef901288b302947d24127814a11dc093445391ea11364a882b3141110a62148ab10ac62aca214c55b0aba2aba0eac3b103a90846179803f08f232bc10842098a8214ec1208580840b08241028b3a832311ac0c8418981220622207c5d908250ea620580b2874f09bc17482868487090c0dc43a585ee21f21d1c3f31bdd0e8638d88b0873f11bc1918db8873701dc2db8df8872f0c8c161434d80b213ea19cc4cb0a8107e60d8827903f10cde191832114290cce238891485f7119c23e8700858f1f5c17587ec8587170c71042a9821e044c0ad845c85472c2c1bb8b0885432cfc5e94209807208145da820917810a7e031886c853b050469e428d81560966145840e84a714bc73f82ce847b053c08842318bba06c468a80c70b760cfc214422992362462113c30b0a8108964a889490dde2502110cef9043e146c2878aa2843f3be455584cd1df223aa101c1f703fa090477241fb81e232f20f6c1f30435073e2a38e7c838715b47da41b58ae236120d4c4c9067e13e20d3c277022906960d28bb101ba2bb20d2c0e301b62b820c1c183092d064e2d985bb055106461ac8e4308a50636235854906b219cc7404171861e14ea0a6cadf15d505162198dfe81930bcc2ab8f4c81830bcc2ab803f08f23d5205ec277017902fe0f4827105ee0bac16740bd9bca27545b48e288103058424b407b83e6150203bc3690a8101ce415847708e6295a02fc3f1110501761c683930112013202cc5b90b620a9a02bc78d05ee1e4a017c1591e75008e1c38e1a803715ec2c083b70a8100661b18daa80173f5c10d40098c9e184a003c0770046001c6608b30800f0884003808f16620c24824400780122cdc1dd800700da1f6458f8009166e091c594814304822c9401a81a5164e091459181c3003a087c0a6802319822cc42c886f70cd20a7c30d40098012139459184e10046002c03181b48017008c015400980122cc40118cc080130884011800900ca00aa004c0091a360024003808d1a3e40ac5914009800e0024591800b164e023468f400b80122c8c3ec8b1f00322cd40058b29028600bc598839d003500be011808f005e034c060401b8b1609242ac80231662166c396872b0101002e2c582490ab2008c3ec8b1f0486350c0d98b310b360a8400d839d001500662c582490ab2008c3ec8b1f000e0ea40a285f31652090c03681b3011e006c598859b00171cb4040400980162cd481483a90fb22c7c0038009164e08e481f400b80321f6458f8007001601740a1813f16522c7481381fa801700640058b270b160a8c3368d530325002e00c8007011a353c81f8b2504722ca41498b130cae1874329869d000e002c17d8b1d0592)) (q (ReplayFast.packedGroup 6 0x11a44124c1d9cda0ef424b4c17878a28ea4dace19081631323fdc0b1051d1fd63fd89b508da1fd2493c3ef124d305613b86689813388c423823503fd2f762378948944b1b4c5ee4a13942611d42378a24980f042c7e5445598a2395c04e8454980b05ec47247fb88f211ac3fd4a81810a03f2413ca8108da209a088c2e51bba04425f1c30b08b913b61f884ec97bb1204199491f9c46247c4234903878a240a5eccf4f043505460a880ca94cf3b44529c30b1955284e509847114a50aae2ee83ed085e0aaa510c3cb1441266e11b81b892af085c10e8ca11fa122364cd89ec86270c4c206482980d63efa30fca6703d50d3611b834c8a27187c28946718b9a19c2008c01110512216019888c90f716fc44240c988f203222e9c5c50ba51fc64ab8a02899f176426747db8fb60bcc17587f08fb721ec17687da97a706bc12a81d8978301247fc4bb9908e388c12a81fe92c709540ed40bf817e258a5dbc9f3176b11bc4e7482388ce11cc4114bb3864e396a592c33f16492ec619f886a90d30d7c70b458b90d2162a1efc3df173d06660cc88f094cf039432b4455863a11524c8c99111e925fe4bf82e911dd1f8673690350fc1264e2ad866a914b0cc47d640bf94ce229405f89928807101c201847507ce2862275c3eb090a13aa15cc2b912a12eae1768b0a96532ca43ff4b9f876215fa5bec301030a058a597c093130504360868b2b08c216ec5b44b2b821a118a507c03d08c1257e5b48e26901b20344af48b3965622cc510495f941e20624abc94d056623c24aac95512ae11d44af495588e211bc4aa4b278d960fcc3f04b2587ea282a435c5bb1415195e80f865710d5203623b84751019293e15c87e88a1f40245928a4e854f0a9c6de850e854f146c1538b2e8d7b09747e2892a8a1f143c15388f1054e143c02c86bc960f223c17788f4854f140428d8b270a022df4153410382062c1a47cc43307da24e2153c501054d0aae19f8a0a854f1804155851b00b20a9c07288f90a3601645d78cf9173e22244fc89ed13ae25fc6af8d69017d2e9e7d3871896cb22244fc81e912fd0aae3008b4f0556146c5b242ab91f202ac0a2805911f2146c2df8cf7175e0aaa277c47709dd23e628088f8973f01644a54b9d9efe23ba5c8c21d1b0e078a47cc51b0a4227ec47c8b7d969e146c02c85e310c2334c495867305112dbe18f8a2e96cb0164153c94b05720a9a47ccb4f19a6148428d89fb0a362d9444488f90a3627e428d860112fe3a1c4f64b6580b2146c4a54b4f8a360e2602c83889687132427d4b3f80ca099259bc25b004a078a511ca23166d163e239858e94a313b443f48978aa2153c44b4a238a8a15444634a119422288c23a8a5094ab2cfc52a847114292cfe2378eb0834700240d14b37955a152c46443df80c601ac1ef4b358cbe2e7a599c0c305fe0a9202cc4c500b12cc658c89ee830f019403481868f633e243d347858ee21ec401f8784965f143c4fb4a1188de11c450844ef85e20294277487984ba3b8a02cc50f0a3601644fb42c7858e0bb41798878941f11e45074b2d87da10b24c1c983150122ce23a8a4e8d970fcc6ea467780c23daa2e4c49702b6118a292c3f708b91066384838c80b3016429286ca80b302e402c42a78a361e9205cc1b10bbe3f3202cc0b90c0206c42ef8059054e146c33b40598a3602e420c82f50362177c02c8c410b7e27b44eb89c90902357c38f86d3066626e4228900f05551146054805e855727b44eb89f90ffe22246af88b308a10a9e1398cd3054e0aac0ae8d6b03b5016628d8058883306c42ef82a720260a9439183bb018615d40368261004a2ba202cc1b113da01644eb40b98a362c9a02cc3e70902177c20c85b900b20aac17a80b91fe110662e485df1ece13ec19885590832336c76a42118aae0842445c46d111520f624283eb054e0aac17a80b910790d362ef823904760d322c7c4810b7e163a595c47108de283a0eec54f03b92ca617888ee8b1f3f0c2c786a4964f14844fd458f8b1e161c65c4b25a01211dc413490987ea2422379c2ed05ee3e3c23f81050de61c62591c43b05192c862178d9a963f0dbc29d4b1d809604da58dc47f1d9d2c2e082846d16152c3e7eb8eda96171c1c33f8d5c82fb05f409a815701ed15e62bb857900d90a76008829c876715dc75c83b31b55047e08283eb023e2d0a36bc1050dad2c260558d0e95ef09541bdc25b00d90de60318cc683030194034818086eb132c2a142a385420374151837906ea0dec56849d593aa04e2576c08704cd2bae0ef8d8903b52b967458dda95c305647024053810e014a56fc4cb1b8911961888464959f12f476544558096200c09c835708a9140e26385029597012c09c43d787ee0ca46fc810d06d20f8c1eb88eb036a07d429f4ab19bf20da416d8338926707cc499807a954b3abc043826495370ef43474a83813a340252bc3f71f8d28ae350835c93ab2a0c09d49858fda07cc03d853f0b7237740cd425f8096388c12b825f1c8204e47b183d119560d8c1da8f351a0200f248fc091046a099a151c2a3159d1e4e3c98bb3177124661f384ee83a3074448c491b87ce16ba320c5630c81139e62184e718f124660e08af6922f074461c491581b62b9243aced30b6e37ba433c875179521960f98df505c616e413b81610cc237122eac5bd05ba) (ReplayFast.packedGroup 6 0x102c26f85b9081202ec4b9844706020a9c0c2839519d6046c19d889d0f960cfc72685830a121e3a05dc59903c501be6698301000a06140dd82890b7616d40fe80bb040a01bc0148d87011e023403080650cbe032c6d081410c8e10341858309124e1a3c5058119110e2cf2037c06f02990a6e2dd826186561032102c05706021034185832706123fdc1ec87af14161244102406f819e032c505806700c20cfc03740bb85120014147840b04c200a403080cb1c1207f432f80bb00c60a6a05dcd8700c236843238301030a0504046808f0b7606ec0d4867711360e5405d81190ca908163db8c7e8233134c4498bcd01b6304205dc057167a046410289dd01762542130c28f08160a2400285b909ba098208dc41f0842046c18d426184c225ce4c581e28f8b018c0dc4261851e0a240f182a70b76098420585b90c7e36841af87c50ee924560358b3e86bf0f6450e835f0e591f1631f840b060206143978311067a0cfc7fb83930d1e069402b86558f6e19520d2c301034a0cec08c889284c3102c18080cf019610c4210816d19d62272002c005051e22dc7cd826101610cee19d80e301b62b5a19dcbad01ba2b8a130c005051209d42dd89750b6a22dc18085b9030a1f1419d80cf04c122de0148d87011a087219dca0b06220cec19f82088f8b001414482750b7625d408986030862033c2488aeb16fa2e4412a825b0f8606e23dac5fd08911e0613a876f8406260a3b5c51709a11cbe180889d122a015a382cd8f0a751b5e265831b113a0db41ed46c9819e111c0a689390f8919563d78c7e84c3053402b82608c7f019c03082648ae3293c4034005851e0014058426189221edc641406f84ca3ffa002c00506563652002c28919a6266408985b90b6a0014120836d06ce0c4445b806f019e12445be82610536018c2b880290a7a3c940ec429b83722baa037c2890b7216d4669824106220a6c030806e8537032c24a8b2c80df0a3c01483db15cd0016144828f19a6266408983010b7216ec037806300c201940fb80cb092a260c02a829b000a1edc3b5805716f6315c1038c30800b015466981f713320614002814d207e0894665801a844b221c36b851b1111001666981f700aa191c1ec8301030a05044cc84950376102c00281b90b020d0448a903f044a0a74269c4d301b608145e28bcf17921cbc31f44d39806304c2c68c0c853b26042848bae844b224c5df8950800b01541ec8cd30602149c0c281bb15d608b41ab8311122a19540028225112604646168349185508965dd80db17fd00161ec8301030a001408c82250a2e2232112cc030b22303208cc517175d00161808893044a2fd45bd8c1118ae317408c8004844b1b243c182c713ba2ebc59e85c1040a1c3426980bb0d4e089214dc5b90b6a2cb4188833f0b02150a037ccd31332044c1638301030a06ec014804d0f021dac02b89730f6a033c24887b7157e2fd45bd8b0518622f346088015023201bc382829b053a2c6c3b747b5851216d42dd86030862282c1848a708f031ed4014828919a626640898185019e12440d28b7d11261e043e1c57917aa1c8a3dac2890b72334c3da87bd862209023dac2890b6a21ac21886028eeb2b6c575411f8fa21dd43de87c30f321f2c3da811f0f0d26661b78ff6930716e4461497586de3bb2249ca6b12ea20d45468493135d0a8e1618a43103a29342758994820b041415180bb1435230e1b38540913738ec22f489594ba3144542479795123144532478f95121f3c4cf8a988f071e0c2a8854f0a9a22523c1c7831186155c51747838aa6155444d47818f022cc428280928f032cc4282898286bf0d7c18d477f9d8e0c6a3bec8d1156626bc54f89751d0e29aa3b9c7730f1e3ff43cb476b8efa1dac3bf87830de61e024b9c5510aaa1f224b5cc9b143d259e461896b152522e64b3899915223a4445c496b92e625aa4d1cb6f14b9267e23f81a492e729745538e87134524564cf89149063231428b88d08fb720c454389a5175625b230ac9730fb6185465742a1854225ca57dcafb08592b9e0818ae70d312bfe197810295f703a42114583883a160a573c40b016122765738347913a0d1c1a88c7295cf31ac57e834b18d1052e0a58cd095b7266c0f14a2b87b20c441d68393008e0f8250fcafb069e0d4c58a49ad8ada3fac5878c22916f15b42814211832e084244ecaff06862c02116c4c7063608b4810827503ee150a3e2c4910f5e1edc64947b3945618923d7c7b30f8a0f1c3d74791871e2574151879085432aa441989ad19aa2a2a082c2a11026262444e8a1f03d204145d447d38fa6145c3e546d7925a1e1c45b887710fa22f445886d70fb92456573891501b63b8456d4cd58b822eaa3d9c3c507961eca663c1d71e112f562bc81af1b560db4036437587ba0ec469a8374837f326451d8a6b17aa2a7a004c009037d330611e83672009006e00d853c997f132c29e4b0d99ae0a3a57dcc8b06aa2c3248bc9170382071457d4917922e2be25decbbd052e0a4c5e54bbd977a30fa65cce5d063532be4198a69135a124c5454ca785da13aa64dc3090d312f6e1948e18943b0eb4396499f81ba267c50e4915922a28724cfc351068e2f6a4b4c50d0a2e29645478969117e3a1c4cf4a7f94fe12145464c658b720c6a630cd3f11911f1e28687c6989b07a44534c2588ee))))) (q (q (q (ReplayFast.packedGroup 6 0xd4637582c7175e02fe2e086fd0be21abc3438517017e0cdc201422d845a0cae3b78288845b02ec11682d1851216d42f3422d845a02ec08c85fd000a0a3c0788dbd065e0f6418082d1113908b605d8dbd045a332c14e42d189961ef2116c4cb0176001421b8dbd02320cbc147828901e216ec2fe829d07b2040c0f181df06223abc1164259854e280a0dcc9a512da2aa413882d083030dbc80540bb81760a242dc826b0b760a3c04e8119058e0c0412c84d910f606e40398ceb06a206041ba8669065618521bac32f18da0d7e18f832314610d46675887b06021c140a0897506161c2c3ed834598da0a7e1908323142d06e626c8301054e1c14188830b03720a6e63a834518d9096605d82890b7216ec147809d02320c0412c8ceb053e0a6c3be8bdb06bd0a7e675830110f60d4447f877d06be19a414f435f87b2326463e435199d60c040a0832f07b206fe0df8c7c84b30b1c1538141053625d4405811a843f3a1c55440bb851216e42da826b0b760014147809d02320b1c220821f09b221ec12c807319d602ec33481410c2a0604195c2ab05a3269473588c48557151c1cb41818302229a05dc00502320a3c14485bb0b6a16e4220821f09b20964675807310f603c413582c706020cbc38585f10d0e0aac16880ff0176107423242d185a2261a05dc0bb11390aae144800506020a3c2dd85b50b7203c408c8441043e136412c8ceb065e0aac163887b00e61c2c37e86af0d4a1c6404e86150176227419f85fb0ac61e5a155c70506222bec36b836f19b109660788301054e1c140a0831106162bec1b78cd903721b5a10fc119000a0a3c07780f1051216e404e830104f606ec12c8ceb043e133414d877d03fa2f6c1ec80551932068e6068c2d16ee314c5808011002a081c0d1421f800a0464147809d051216e4078825919d60c0443d821f0cd2050447f877d053f145c3ed421f88820a3c078832f07b2227419f821e84b30a9c0a0825905373654185824084b30f6440582a708820b1c180832f023606e444e841d14ad06e628d8bae82830d9c120411b8b7e1e0c37e86af0a36148444a41199d1a0012037c2f3100d015e54c848114f100163fd800500de2c34014808f00ae12dc03280610512334c2dd85b5081a0c241028a0b0931015e02b87fa81630d241a28c6a80af334c03780291b0e023410e8289000a1804147806f0052018c2dd808f1246361c2da81f70b7201840878005085e033c21c808d161a06ec205805704fa3b7c153865f037233ac2148c5918262f3c5fb8c4301b61c4202bc065085e102c74d8063124607dc21c811b09523bbc08c85410622015c3c182c7085e12a477783710162006c28185c10ab21fd428b8772823701942058e9b0c8e248c0a0843900c609641888d8b0a820a9c675811b09a615c441a4259881610e44918085083e046a037ccd300dd089663d8c550a5632120c0ca691cd62652082c181020a1f2a0c0c51b0fa501be037828e81631e143dd87710f2a1f0455a84ea80df01bc05841058a42146c3e44085975e146c675406f800a01bc14485bb020a103449c83090bfe08940c08085043a364434c4225800a01bc3008105051216ec2da840d0612282c067814d053624e418585b9044a0a9c3e9422580ae0c0429d822507163f8408fc19b0439041603780050eea12cc3008439085e033c4da8301020a0a9c675833b0fa504165e9828f085e033c20582890b760c044ba8113096212a4397816303c60cf41bd406f80de0964037800519761034193832b040a0c3c184830b020a0a7c6c181f7055615042ff82a70602047c67580dd9796037458142ab9b0608141bb8ae6844b31f4581834b18e90416002806f19761034193832b06160c3c1028105019e053430085ff044204642a084ad03ed0466153811e820b00142ff82ab0c020882037c28f000a12cc0028601081638240028439085e033c205828900de04147fb831109621cba082c1fd022612c415382cd0542033c397831103c6262c1c88791020a047a037c5b9085e033c205878100de046404a81e282333f841ee806b03ee0dd2037c7bd0e5d001614780b100de0a242dd8275116e3e6c0028185023224e410282251996255c12a90031ec108962dd893907b21dd40d286c8840b141c7fb41a58b6a2ec208cc06f051e0a2413a88b71f360c040c2840b0c0610c406781190e5e0c447fb8491034a1edc02b8c7f18de0d4458241a5851e26d4205860308620a2413a8185019e1cbc1888ff70922069208cc2890b7622dc7cd85b906be078a037c28f0162334c03781190bfa00141538185040a355c6aa80cb029a1eb2102c06f040a32f405d420580de04642fe80050512081414d8029011a07f4030810f088e19dc7778224888f032c2da85bb10d63de41888ff6840b0c041538185051216ec135829b0bfa24e428e820519d605346cb8ddf13e9081615380570f0e1e643e587d10b8239aa08cc30100de00141538185051e102c26f81fd0bfa111c08c80291b0e023c046806300c20e54065810f19d608140dc85830f0e1f2c3e887cf16b6172c3204583854e046c20f83110b0615c441987f3104a1fac3ee8bc3102515c64e08e630ca9107e2b8841f068619565f78b72883f302c06d8bc6840b17f419f87ad02360d241a78c6882372f2406d8c0c82330a242da85fd051e) (q (ReplayFast.packedGroup 6 0x58c180818f0337259c28689691541063e1ec85170a1228cc19b8a97078a31aa0a0c0b1062a0c4405a853a827b02c418a8309000a396c18880b506020cfc1ec853b054e04f42208ceb037d046e27284e3187902c66de8005023602c2077c5b30b620c6a058c0ef016a0c640a08f931b7a0c2c0584163948a22dc08c40b187b202c20a0c30b0632058c05a82a719d60c041ec8141085231e4640834318e1058e05a84cb02c614ea0c0c11513aa3bfc09b4163816a132c0b18f9306160f646ca80b186020a740588c69069e31ca0b1c30b000a396c1ec8f2b00f9050671f84f8827b0c2472d833f1996291422140b5800a291405a860f15d502d600280b5027a05042fe859507220e341938a4502c505e64d2896d118a297c10f8a9482df1c3416188090dba0fea0b1cd8708921a620a0c005016a04f430181410af6175c0b18ccb17660c341878e1700d629143f0844282c715ec1c683b10992385a0a0c141061e090453381d51c45050640184cb0281036e06d8c0e827b02d409e85fd000a291400280b506ce0a9c1858e5b19d60c04224829a827b0d9c2bd86030bae0d4205acdbd016a0014077811b9b6a0cba081c06300ca1602077c2890b763192076c8d901e604ea073c4cb0e09031611d8264816b001452280b51f4624ac1ec88b70616040a05ac289016a0c2c1db807d07b6023c58840b5863202d4002830b1cb60edc3da80c50b0215ec033836f1ab103162da83b71c2e0dbc6ac8cd90c7e00a40f140b5800a0c2c72d80b5088502ee4a282f712f102d62da8005062e10b4745815101960184399400599a6001203ec8d519160d246444015812a0992002c2890b72136414485b5002a00142f340558e3217e2002c05506ee001202ac0bb000a015403e828f051200542ff866902263a3405a85fd013a0c04665890b0ce603bc07880e92032085c10d81df02c634a419e9001166a039c18080c51126145c59740e7975e325c28b8ca30556281205dc00500aa01f41478289002a19a40898bc10b6a0c0405d83750bcd03165828c77069631fa05dcccb0f8603bc074901902c501f602a807d010b07640ff806300ce01ac027900c80fb001402a81d9051e0a242dd85b50b723a3400a807d06ee179a03ecccb01e20cbc0ef877f062232a429d401581761804110800500aa3a3443d80bb051200543008669010a0a9c0b7811b19d61db45e0849b051e0c0409e8181018a03b40738179042e3cdc5f98c0f1796316c5de807c82f318b439140c58c022f4c0ff821b031e25ac1ea84b501f603140bc82250541063e188830b1f6e22720c0ce6d0fca085c12a819b0afe0cf46638698827b21ec33482a702de33ac04e8301086a12c4078813d02f22f4c036833d068e0a8c28b8ca282df2aa455585450fb5021600280bb0512005430085b9051e0d9c7728085041204641de83cf01e203b425b4085800a015405d8289002a021477285b911860d9c3b68bc102de15e20bcc54d14fe081a0b7c301051e0a2409e81790b7216ec0b780e702c612ac0dc830918fa0d2463a416f82f2034c0dd816f0426078a0b7c20106022de473a800f160504f60bc84a901d2058a00ac0bb0c02005200bc54d0aa628ea00ac055000a3a34180832f010a005c15380bf0442034c13d84e1172e30a410081bb04aa400c0ff8b73189e00540c781a10c92192c328860d16260e6461d862d15f9005e00280551d1a0a3c05d8289030208845cb8085065e16e42dd830104b6005c6d5831106da331c1ee889c802f400c12d81d902260214197849b04020c040698cc10af20c6c09e81791952077c0788c6d16f230bc73a8c0f002e05ba0ecd005042d02ee02a828f000a3a3414485b50b760c0405d86690c060974495808504b20a9c79b81ff045a076403380f101ce3de212cc3671fd61af2116c441092228f464142078bda153424941b986360e3c654821303b502fe14f835f14bd02ee02a8cf30c05015605d86011b7a02ec2ff800500aa0cac15380bb164621ec675811b017e06e208dc669184a2934236881c817f2c8c1538ceb10f60a241358f7710c639ac41840559b7a02ec2ff8055175e001405d8b23101a21ec05f82a7037102fe00280bb164621ec02a8783058e0a3c144809d06f602fc4c78819148e2c2c4b040bf8f0621ec163880d0dfa1abc406811b18a22a1a02ac783000a02ec59182c700aa3d1405f85ff054e17042148ceb0e0e32947308258817f02ec2ff800501762c8c05f82d080ab02fc002805501762c8c1168ccb054e33ac180832f053e2dcc61481fd189e081c41840bf800a02ec591843f017e0a9c454422d800a08b41468f4506890dee2dd8974868b08b46658005051a0b461478289013a16ec4ba832f058e0c0408d8ceb068908b605d8005087602fe7a28005017610fc21d84350b821e0c163828f051202742dd897502360a7c15140bb817617f405d80bf05a102d633480b483472cbc38040bf817608b400280bf03460dde147837581e204620d1c5d703450d46264831110d1068e147828901e216e40f181df131608dc1328065012a385c1848394817f02ec14485b5017e179a08cc1e31336077a05fc28f000a03bc07880bb086e17f41ec822d03fa015404e8dbd0dd6046440582c7060209ec0dd81e303be08dc132865f06a202fc4b381a3079622e205fc80b017d) (ReplayFast.packedGroup 6 0x142413f8a9880af1c3c369805703b1044e51e8491000a07ac2ef81b101a606ec14881df03b60094124834d09922d0c7b383bb1c0e01b4089889111ee030c0ce820b1776308437d8be4846310cc118414787de226a076c0ed028e111c12f41478152051c0b8c43d1251051e07680a919f2001402c8171102a051c301825d042e07940f1841107e20c7466780f3026a076419983dd083b154c4e0433390f20cca1eec0ff11ee28fc4c3414799f2051a199c9df1382281c0c689ea82e303b41ee80a919f2384c70883ef196a02f40d681b9088a180c12e821706720c2c79b8f1302e103b605484cd00b203b402f82fb8f0617f4385427f951228d453c83c505f503b62288c3300b2224402c827f07e203b202bc50900ad03b60548cf9000a333c60c8e89102a28f419985c11d260594076813b00a2021c0f1427f80b209fc0548e13087a0cce284841d153109fe0548e13087a33e41f780bd1c220c740028059066623dc2d5827f04de13544cb8989144a1b7a199c0a91c2610f467c83ef000a3a2447b842f0fbe025c36784bb083a015e51a80570665111622281de888f10f44a3444581d60a9221acb070a0a0662217c471138110b646388bb1e3e22b21c1c5df03622d0a1bac38306e910ae4e6846f13e110a61f78e070cd1107e21d8946883b02a40d881df01da24a2127c2650856093a205c3210fad100e53383fb8b2a3b921fac82911b903e60d88aea8117022c07c41478362051c0ef41ad835a258a1f1c8df0c05097e02580a904be0b1a0d3c323064226c20a3c1b1028e09dc1f88e50828f0f8c054892901d603cc43782a50c2e33ec686814717c6069a1f1c0a901862b8415243dd815230121eac6f104390f3e266854d0d190f1e1938ee506ce32e21dec475138d0e6e4d68512872f02cc720438f820e15e21bdc3910a7615040238f128337066c29d43778096211c71181f11f2e35341c84375938a119c4e343639bf616dc1b1429f898e0a7a1b6c3ab11b90a7e2bc853d0a763ef414f436386d23b4c78e810b021a2a6a105c5c10aaa0674105434b83e60d2a1afc32707c50d561b4807b126616dc55842b5856a146c2f18355000a36644304355856a2d3a1a9c8e9056625120dfc54d037d0846125821082ef13340bb4351800a00b20a3ccf9028d0d2e26588c2869317342c743478a9e36320fcc00503f1051e60c8a508137051c04d43458b9a15921a1c1e50c4d0cfe13c881a867b130426b433986161492195c853057a23c218dcbe111e903b607880ec861b031c07b430582be3bba168c15b00d9022e015808b01ed0b1e6c0813a857336642f182b5000a146c43042b59b860a9a155c81f132e1bcc4b242a3808a20b2150c2c105690a7e1b1806c853b2704503835913d50a6e7a58fc0851b28cc2a98aa284b3153c2a689b884ab00140db42419046209a116c80705da261a113c3cb05f504460f98110844b3ca42a38f5a843f0fdc1b2846308ba323c0988d510721086e12381b88413170c4e44207878e2882101c45f02be226a0ffc5c10e2507662848a98837f2a4c2a98a268343068452b836f165615bc24b41b5836a14f20dccde9060a117a0d2c36f067106862658b1e800b3664002419b877a08220c7c36500b906064be846f12ed05f60be85510aaa27ea0bec88f0a9a22220bcc1e501fe0e6a0bbcf4b147101be037889082c7042c4af8a4a828312f43184119812a0462062c0c5112104f609e8ad501c62e4a09ec0e101be2b8a08cceaf04c902c66e08392800b02c43008004820b0d4c1aa8c6a81b714243e6407d90021fda002c07d000a291408c8aeb0f8a00a203eccd300f90316175898680fb0a240028a45051e04f406785b9016217fc00280ad00fa0c2419e84db088a2bac0d7817701b501f628090011e12091403e8005173e197c01480ad0cbe078c0628bb915fd01f68008f09048a0014056813d0b7202c42ff857702ee01f206dc1050602050406d8bca828333ac5d78515057101f66e180cf088a04140a688b70052023c792822700f904f666982890bba02c400285bb028204f400280b10bba16ec0d4833f034a193c12287e102f2370c0b141798f020d9c2588caa82c7069419f85bb0bba340c2588aff095235e446d842c8283367c245831119be2c9a09ec0a7086a05f2058ccd30161039e035897a816b0fd447d40b1816202d400280e7027a0a2449586730d7904f600280b10bfa131405a80e7054e33ac18081fd027a0c240a08db502f2063c62c8509034206044d4413d83fa0a9c1808e5b09be17f4675817902c604f40d4818f99c63ce42848180827b1104636813d18a9039e26580e70a760a2435e8311200106064658aaf15323a1c4b8416398e2316409ec3230341039e77280e7197e0dbc0fb806300ce01440c040b1816a00140588ee5027a2ee41018e6903720c9c14e819b031e058c28b85090fb22ab446489a71d0e25ba0cdc30118b206fc0cd41b9816a02c4002813d037207620c7c18f12cd07661808e691dca2ee472d82030ed6259c0c78b6518b106fe284851718c22ab20dcc0b11cd204f414e41a194d231344ca418f8ab627e20b1cf2d14c104f605a80b10a02001477282a7027a050418883091006396c3be851702f105068008288827b13247c98311061228ac1c640b1827a02c418a830909b6001472d8141053a))) (q (q (ReplayFast.packedGroup 6 0x165a0d0c7211abd05be2a68f9482273bf41e940ed9da232ac18e83571e4102be2fe80130a3e02ba061c5c102dd02c621e84c907de3894667881706163bb2057c51710ad017605883d8802702bc3008059000a004c02e80af0bfa3e2c74480b9130e030c503827704ba27d40d08a0301da044a0d0c0050bfa40447444113897a158c19287190dc6121c0f282e51d2e03fc085879b0a2227aa076c47b08fe292c4f540c384ee09743f68dbf03e6011417f84cb036902e617488f6815f004c28b850901f2280202fc0af00bd017607680b90186017408985fd0ed5044e2ff85fd199610c428b83cf0b821bf436a870f0d6600144e789f3073e23d202ec0ed0172030c02e85ff0bfa044c28b8bb6822717f42668431010901762ff85db0bfa06c4665843102260dd434a81d90d96108402e4113836209dc0f3887105fa108427e8b351fca3ea46d384190d61030e07685ff01da044c06181a6822703b408981a0840706c40ec8e8f0406176c2dd8e58834317f4009844319960682089c0ed0026086c0ec85fd0172044c10f822793e614344f7421f8a2e17044ee8a010b9a12041e78a050ac63a92089c5fd0a2e044a10dce8f060a051a089c9f308e211cc4df8805064e044a0ecc1b1035721c443782a50c2e086c3914113843e384205cc0ed0bfa1dac05c80ed0bfe044c07685fd002603e41fc81a1802613342218084822703b42ff801301da03e42fe81a10226069e2fe850913de27942e089d9140215341134113802603b407c85fd0226069c28485c113de26ec2a9870d0d4a1a9c3678553078a0c841bf83571d3236ba0d3c50913de11c44dd411387de37bc33b8cc906bd03b602c81130187004c07c407380e62742009c0130c02016400985ff1151015e02b887305d6238a02bc2ef05d221f200bc3e709dd004e02c80130bfa005c05c8112802f01640028057002e004c2fe82311d12097422080c30225005e28480590026005c2fe80b9140501ce23789f4802f005c1918248802f016402b80130bfa005c220825d0186076402c8057002617f400b8f57088209740618a0300e6082c4ef407396e20f8c03940c381a606ec27085df03622ba40128383099215cc2ba84ff00da0c240618b33188a317c5eb82a5044606ac6f48bf8802f015c00982490bfa16140028059034e09fc0ec800508de03b42378005002e155410583a0802f11bc00b40ed91961554076427f8bbe06c462041a7899a1be400b807308de03944988a73117a2a744ce819d034d005e2e080170e1e24c427a891c8493015c00985fd00b22742118c32313a108865e083e08027145c3018013035a1342105c5cb066a120467641bf81d627720d6c5db036206b20dcc31106120e4a0d6c1db09922d0c27f81d50612129a0d3c26f0b9a0ff20d0c9cf0a0a272a0a5c517139d03b62e0891102dd017627e87170911005e2e082c3050a05ba009c057034e005c02b805d0026145c07689cf057e27742848a33152e048e1e28a4881db332c28b81b1000a26441a6887080bb13340df854d0aa6015c50a84cd146e17ac02e8509051903ae1f384810ba101762ed81b11216131c50c84ff0b9a12047fa4013802e133402b805d002602fc0758437010903ae28b85c10dfa1abc2848a7719c2298a05fca550a0a2842009c5db099a0cbc4858ccb036208041488b37035a11140ef80f101e603ac5a18871195a333438b81b915c2013c0098517112501d628b8a54802f0f642668057065e001402c80bf02e208840d88075002e23f428b899080eb11046454017899a015c02c80bf16e2005c2e086fd0d5e1c3436e80050a2e24f46dc8a6a80bb016402b805d099a01d42668085884a088203ac3d9065e332c05f81711915017602b80750362017421b827e80bb06c4266805905f6001404283370a0a0172042c4350a12145c5088a771746298a03ac1df004a03ac1528d9d03b50176266840a80af015c300805700ba10ec26481b107e201d47b3405d8bfe09fa02bc0850bfa017402b83c715a603b40028059029628f44968f8b0b82048a0a5c005182a19a43cf832716d235446f040859866180a02bc05d00ae03b402c814b03422b4c00280590bfa3e2c0bb85c104ba0214118879f041508c633b804f0439068600285fd1f162b4c1f8823104ee0684088423193321074124414b80ba13340a58277044210f42ed83f113a505c664c8c17153d052e02c80ed00ae017404284cb15a605c413b8dbf02962b7a0b8c0050d06266461980170491017602b805d099206c42ef833304ba0fc427f8f7300e9048e5018a070a8e048a02ec05700ba40442fe805902271424501405d866605c413f405780ae03b4002805902262b4c11885fd085e1244214809d08920e9c01e832700b90e9e49681eb0b82133437c86fd19d228f447988f7050e0e9c2d38ce31d49112602c805701da044c1e3cad309960fc41e3442f80ae08c40768ad3000a10bc334879f0cee0c9c1b2804d072510be1f784cb07b910a602f805687bb37bc76980771bf219dc0ad8f12869b03ac0ef423180b203b402b8c3304fe044e118842913c224b41f8811286672784301427f899a088202bcc3300ad08161f782051c4a0c3c40b405781da016428e84cd05f6001413f8ad30a3a07ac2e0805684ff06c411884c907e23d9c70383111fee044a124c5c10417) (ReplayFast.packedGroup 6 0x1413c40758026370c05f85d7098e066c03b80751165066e00281f304f221b205fca57017e0da4265819a817f02fc459431b9c462f046a783611e4632aa0bcc5cf0bde0bdc2fb87190d023fbc0bc8d5c861b0ca476f43059956359c22e430390ca3c6a17fc01301cd08660f7821885fb173c17b8b1a8423170410842d99c623e3a15fc47d08ce1c3c74986c502ca1ff215dc01310c1006e2bd82451942006a150c005035904960098124851b12043fc427f80260d4c4ef41b58b8206d2133c16908e6129212cc44b0921044e0898efd0fcd0906055828b0f1508c621b830c843f004c180421b91ce3e7a103c5fd040b004c42a4203874a21da0d6c013054100b6069802c834702cc09d4193994a1bd20c4c0130c99052600987f082470d8c1b48dfb1e3a04342db84ab06f504162e282f10e19031e10e85990e5902f616c81148127019c030826681230414580834f15f9022e0c480670122099a042cc8711b9016609d8139029e3f4a009cd9900b202142ff808b0026140405e408b81161804042408b80b202142ff80930a1a022a05ec2bb13f902c61da8494810b1314042805900260aec4fe82bf0cf902160428059017a004c15d89ed0cfa275c4fe85fd1866272405889b9063e048a058c3e713da11bc4fd83cb0cfa012c2408a49093e0c743678ed10d5a0174200817b013a2392042c4c50109024e1958a0281170c6c504408580b2004c04282bb06f9021602c8013010a178459482bb13da19f44fd89fd018e10dc56981b513920f2c287808b07e6109c7f98ef708f612342478277021e1c0434781ad06d20962045c01313c60aec4fe867d13f627b41e58437018e024c04e808a812711fc67f8c50810b016400982bb0462004c02c89ed13f6275c2ed80850cfa2ca404980b10a1e06d44e4819309ea1c7c2c3866a8127004c4f689fb0796275c5948241029206d44e481a3012617341a28a6d09ea153c2a2849f0e3e1b3c36885f50d5a1afc35c8e3d08363acc314869d06b6380c4f14193939213d4387414980260164619867c810b19f406989d713da179c21e850f0325016602c84c5029202120d8c1b11c29021602c84c5010903e61e589be810b08c404282bf002627ec07c821a83b32f0402e41b199fa31420d6c69113f5021602c84c5010a05262fe8230817302e44d588e2810b131404240eb8a8a1a92042c0850bfe01641184085810a004c07581ad0026275c00989ed01d602140a480eb036106b65498a75145e268c0918a5c8293173400988b30902081c1a2849f05ea1b4424486b9114a2722075c01301d602140a4843d1366004c10283d913f6124459782071925021604285ff002603ae07589fa810b004c4fd80bd010a0f8c00989d7002627b40a48447035a06c6009814901a6064c237828c81d7148411840858c06004c0a480d3010a143c0d680eb0026275c28781930a1a2a3a042c14913c210f404240eb952629d452e87690ece24d40758aa2829306c40ec85ff0a02080c286814884071ec450141d98362004c2ff8678836313140098679002606c44f689fb137211c41e4801313da275c4fd848104fe0bf20d8c0bd03b2012c0dc821f0026275c2ed81b104063c2441e89e2843f004c10f41d9898a004c4f6888d03b2004c4eb89ed090227ec25086cd194a3c7c17ec0f913ed0bee21d832c817b016405e42a586223fa415240bd817a180417d8501017a17fc501850d14110bee00980bd0bfe27f2174cba70bed014e6ab805303c50af61b48eec817b016405e42bb90a20af447742a586120e32148c8eb07210a160528e7884930f143804231802627f205ec013017a0c0a105c4c31bed06fe2c286028357130c76940bd817a3b0c05e82850bfa2ed411880bd050a06ac2fe850101a6176c50089cf11ea1d3c3a680eb082627720d5c0130e29064e47787450e8e27dc4e480eb890213d40758ec90e3e1adc35c83cd078219ac6af86ad0da215a471e84a1014a34b205ec193017a14041244199890209fa0c9c013017a148c42840bd8bfa06ac2808227046206ac61985010bfa02f45da846f0a1a272a05ec2310356103c2808c330bfa02f40c98a01033206fc240820b09ea0c7438f8d950cd60c944ff41bf915e152c6e18a7a8333370c45141939402066458381928333170c2e2891283271c3c35d81bf139d02f60d582311866140420785fd017a15142a883cb03320a442e68481068a127c13f82f50da2288c44b86b90986064c1ee42919b8622b213fc49f1c6a2e920ccc5450aa20f2c3d0849f0d9e1b343568ca5174a10b445a88a11e16365205ec23118661a5c11881ab081e30cc2808199017a0f2c286827e817b195c0f58e01017909fe380848113b106660cc85c30b8a14344874199879614340cc8b310e0106ae11881ab086e242c2fe80848357004c118828513da17f4009827f1efa11bc52e81ab051b143452c427f8bfa004c13f81ab13f6004c1468551113e22fc40888aa851b004c5ce828c8357332c0d8834d03550a360da83cb0e0212044eb427f802617f44fd8013036a17f41e5817d04fd0a16619823084ff2e740d14231802608c433e85010bfa0aec124c5230a1a214a118c4c501f2004c2fe821f93f6086e28689f683cf15ec5cc41d988e61ffa0dac5c30b8a2432057c30b0721004e057801300b2147c42c41a78b82)) (q (ReplayFast.packedGroup 6 0x5c408b82c90cd1082623984810b9a15142ad82091d4906ae0b8847307960a342ac8ee482df0bb41a484730d7e05bc7d98a86831f05c417683490b0a11cc24083cb0a1a0624146849f0d9e1afc7d98559031e27ac0d58a06831f15640c7830d13fd063e0d5821b13c905c60b882ed08e612041e58345093e0bdc367816f002625620b8c17108e6045c10983cb03120a340c789bc82e30bb41a484730b0a126c0b8834505ee004c4ae4213842611cc1e5850d068a0bdc009895a84271434407408785de021a01dc03b02d604a20fac013107507ae009884a83cf004c3d141dd80263cf20acc0131ccd02f60ac80bc803315dc00c41d3802618720e5c54f1ee9027e04f82f108e6171a020c39b0081002635686bf001107162a48e84837b004c33341b7909e004c4768948835b095c10c41a58b8a0bbc0d1c5510e1d066e22b8a5a831f156410d41898ab60a320c0cc9f1e3105e625e81fe82830a9c14e40fb80261a22043c5570df9012630080870092066c0c740e181560132045c6050099021e19380490c02066c07d808706d23fac0d2814102f207d46ab865d1db21c6c1fb86771bf20b741878ea31ffd021e1b280fb009218040cd80e107221c6c043808a81c30d9430080fb009239a42fe80051c8e066c0f583d10b2a0fdc153833900ee1be423d81a901c105e61b481a5021a0e440fa88ea82e7334c102414186d2149207dccd3040d03860398707194a280c1928a0680bf23e402f404999a6012412e82068093085c1b280e101f6043402481ef04263c4c475859a81f70d9429240e1821a0e447ac821911d5035e28080130d7902de00989528127034c026407980f2004c4a4809301f5029e053894e812739a404980131281024e05b804d02e6024c03c801301ae059407180df1b7a234c070894509e602643da894307b225441e2831f0a9e0b0c010828115e10386009804d078a050414640d7816e05e40268173012601e400989450132250c2fe831f14de0f141ec86cf0d5a3b3420388d3013a038406b835115ca2b720bcc173090212843668ca50cd6013400981418bfa14040a040b7816e024c009894102f2004c3f48169009a171417881dd027d02de00980b702f336f446940b7809a004c04987e902d217a44a180a100f2061413d80b709b2004c26084c30bfa339c0f3417380f211c403980fb002617a44a040fb809a03ec00985fd0a2e254209fc5fd12a103ee009894a814f15642638f93062236aa04cc43109e501fe2e6848107ce170c6a289190dfe1c3c7528d49028601fc35d839d0466026420d409380261e32045cd5703c501e62ff804d85420622010cd87034500762f180118026114a007c5c10aaa32da004c3e908a9000e669804d001605e44228c3f001e2c0c0088d830006037462d808b001100466698179108a01340078b03181e038c00480a70ef1003e0bc804d0016194c5de802d0eee029c004c04d19a605e44228009036e2c0a004c04d0016334c0bc8845187e00740048c5b044601e40018c0f10821ca43ea8779177a0a640558da310922fcc23b813f001e182c30886130c361914303817304a2120c1e18fa0801f0044617400982f2013400580091b0606b2004c021009a002c6698179108a30fc13d8c0f0012003c0c085e3058220ac07d8da31ce9003e5bc809304c6043c1008e75001d06060bc8cd3108a013413d800b187e303c0048b790732184433d8181177a0b120c0cda30bfa0602004c98b185e08040048010800701e41118d8309e22f2c0018bf2836f01340058653035b2ef4420408b814e06b42fe85ff011505e60058179036e2be40e58c1e836f06f40e28af282f335ec0058178830301344158ceb1ce901361808cd3009905e60e981c7187105064a8855d129901360268923005501360a08239047e085c1028141001608e448b823f048e32fc2ff83011246039441b804d110d0506183857d02a603ec0a0400b8016332c0db400b90aa002c7eb814d1b7621146b28dcb042e20da005cd651fae002c42a814d1b7606040e4885502f230ba0c0cfd710aa05346dd8c5b02f30ae4675400b82f208dc2fe8aed0016098a0bcc1cd03a6309a0a6ccd3060105060a68dd30f1102fe16d8e7280ef172424840758a6e32c2039c07500ee0a9c2fe807280eb1a5403a820100ee03940c08bb7028209c434a8075040201dc072842b017e087203bc07700ea080434a817903360dd20bcc375028201dc0c083690bde0bdc0bc855910ea14fc23d81e51a0e35a47f741418026050210ec1e90ab617ac2f782cf04a61a1c2d187211c5507c602583691da614fc2db81f11bf20c1410e407580ea01da0ecc10b03e60c0a03ac07511021a5403982a70806180a03ac0751101066e1b180e480eb0dd42fe869500ea01dc0cd85fd06ea1a5403b807500960ddc5ec419b8216247c58e414197ba250a03bcf0d077a26da03ac07700ea295205fc2f7030101de03b869480eb1a5403a8077809601dc533816d1aa207641c2845d0b6616ec38440778d2a1b2c7568af71c4501d603a850d142101d628085d700ea004c03b80bf1e6e132427d84ff07763ada05fc6951496079434a847b017e284c4598a550282255205fc10b163a055418d40778bae01d4009869500ee042c78d82e31f96039c0408e1706221a2a03bc01300ee175c264886c80ef) (ReplayFast.packedGroup 6 0x2c45c5849d171a2d6421b814f1ea63bac2ea40b1800e0eac2fe83e100c607da044c4810eb9008e003802300ea001c011808903f902ae3a184810e7d02260118007006600c429c808916a62ff403d8bfb0bfa2a945f6858d0e9d022601180071e4a02240558235012a4052055c117006600c4055807b168e2d2c5a2813316a2000402d8033006207ec56681c10e0501ee1d5807a815717f41b64089811200cc00983010e6e1ce417b8bf08113008c29c85fd0e861d3c1e4873b08fe3b4c3a04023811200d40198beb006600d4323800700462fa42fe80a38b121d3a044c033006a191c00383b7063217f470e8be9014615fc11d8088814717f43238033006a2a94044cbe70b221d3a03dc38701120f6a003c0a3000e01ec05580c70721001e0848007015601ec4428069022901ee03d8007021202ac05880350062191c0ab8b3b16d60c440a2872b082e1cfa058c00702123e8c0588dd9022a01ec055803300622d32058c0071f46373477280a382121d0c0c880938bfa1d3a03dc0ab186a042400380ab01620454442402f8026233a003c0ab0212001c53385fd005e0e1409d8e22805f00dc018803507222d9c442898503de02fc5cf8b75171233140664007815600c401b811f006a2d9c0f98885020e0424003847b0bfa12540c783af0e762e0c1e4874e800f047c01b803101562e1c01a8b6703e6001c2fe802f086e2e12017c109112601ec3a1400781b202d408480ab000e00bc0498647017a028c1b8881b0fda176c46740a381563da2049c2db03e604cc6438370800f02ac08480d9025a0c4401880b5000e07b418c830b06e2104418b8069076e321c40b84cf0266050416e881b0bae1d2465080930f6e1ee40518d010f7d0506018803516da2dac2f98b62825b00cc01880351ebe3b9c0f98b4881b302ac05a8f69015600c401b8885006a2d9c16d8b75020e07cc08485fd01b102d608480ab006e00c401a811f16ce221416d81f3020e2dd42fe80b501b300c401b803516ce3adc24a8b89019b17cc5c340b5815622142fe80370062042401a8b67020e07cc16e8065006200dc01a8b67016a132418a87490af6050205ac037006222140968b57016a03342488b41170e1edc06c8b850cb22b4208fc1090156047c03483b503da133c08485fd0e86062c39d411f83da0dc2084c0ab006600c401a81090216221409b8b4903de0554643811f021600cc01a8031169207bc52581371c1e051c633415586d626820a3c10b1f96176471683f30b7a123413a80b3934202ca08fc16f028d04262fe81550156066c08481a106d207c408f8390834330240aa419b806600c401a888516920da411e8b550e96156c3a741558bfa1d3c0d1874282832dfc0a08b5e828f04dc7778155028d02ae2fe804b015606820c8c03700620644351819a80f700dc03d87551d3e1d62055c7430e9e012c05581a3806600d439d873908e236cc2a78a3f0d461cd433f8d9905aa1cda055c1d901561cea0d0c03700621d0c0c886a30e9e066e310873a83231d046788033006e378a03dc033006e00c4310807b0d4639dc3b0418f80661d5c3b1876503221d7a0c5c74f006e00c4310807b0d4633c43ad41498d0e06820a2c1570622176476e881a8283004c65040ab80f61d2a049cb61171e13a45c0407b806e00c401a86211bda37ca03cc0930bfa01e415888f50a2e23bc28686e880f3034c03c404f82e2051402680ab12760a0c07d818b037a11c40c185530e1e1aa41e2832106fe0d5c0a2804d015605c40c1850902921774102804f07da01ec776810d1b4e1a2c6d784c915ee066c10a407b828a0134055818b030605c421981410a1201ec0c7814880f701ec2dc8110828306f407d83c508e20a0c49d82a70536050438789fd0d520c841bf418f8bba004c1f68fdd0819062e0a2804d015603ec141801302e224ec590831d06160c3c6cf860103a60044235854f0e1e1aa428681cb029205042ee807b1fb905160a2804c83070e240ee8936809f05c4778804d08662a040b88ef1009e3d1c02680ab01f6060c18484330d31060e0268433164238940de8cd903a611fc1e28c9282e333e40b7804c80bb012c02e8ed082df29c467c801307da17642188309141504ee04a805c8107062c0148083027505ae67c804c82d3097410241678bba2c920adc0631ae1026e1e58266810300140f5403b85d6068a00fc2ed090205bc1a382ed02de0dcc2a783c9031e15842af849b082a1734240847302e216140d5849119ba112c01d816902d6059c00f8081092e2af40ad815f05ee2ae404d8ab6803f0ed41dc8ac3158200dc00f87b28077105424d81ab0922112c0b783730b0a33742cf82ed0a9e0f240c785610abe1734240847302e2045c2518abb0d9e1b443668c67030618d434986b9194a0ed41dc80d31b6617e43368ac315820be400f835d0d3e1a843158625007634bc20d41ab82de0dcc1e4849b090216142b5418f88e60a320b8c5850a4e156c752817119ba3074563417195920f7c562416f85da11cc24085cd031e05bc10e82190a8a156c10485c11d4905be0b881ab031e0bb41a48585044a05bc38c89931552084c545421d82e2063c17684730902173410c85450ab6264c75287190e3e17042e286bf0da63ecc46087c10482248210cc1710356063c7ce89f913ce084e2e08ca682e3)))) (q (q (q (ReplayFast.packedGroup 6 0x492000c00100fd00ce1f88260804f00d415b8093012200dc0138245002600cc12a81bb1fae05346dd807b1ff6085c0444093804e06ec00981b2812300cc14480370026009c01982550bfe01ac03183e1037605343bd809312020c240484093806e004c013803303763f5c0a68dbb006a148c4414089941233ac4c388910ace281a03dc0270376004c6b240759ff6280a01dc3cb120500ce01b80330075016e63e82931891009e0e38aef006e00cc01d81cd006a06ec0098cd318360c040468793004e0a3a01dc52311e900de01b8035056e17f428f89fc806f00d415b80331b7a249201ac0350376081415c80b6806700dc0194035802600d201bc013055e00d6291813e806706ec0ac4031829234c2011c26d0a59007e1d782d0801b173c79840098b8635f2003c00901da1b3c6e840018002004c00387370e6a0adc0028728800f000400982b30e6d000600080a30e9d0006003809d003e1cf4000872501121d4c01186650d521b4c0068747013601ec3a1873b087237f2006c00d0a321ca2003c01f0e7a0224003873105e61d4c0198031006a1d0c21c80a30e9e008c332863b025611e44a3873a806b00343948089000e1cc41798033006200d4239812b0c72198c01b803b0392083a01dc01f0e7a001c398854b0aaa155c3a5874704161cea01bc089000e1cc41798031006a08342a585550e96370c3a34023801a1ca404480070e620bcc01880350aa2092c106401f8112001c39882f3006600c40008725014211dc09586330cfe00d431b86af080216b4169873919a601e2006c00101621c92000c001001a02ac04480070e620bcc3a98033006217f44f0874f0e92157400f874108da0ffc095873f013a1ea200fc001001a02ac3a985fd0e9e10f439a85c50112001c39880371c4a0c74064873b065a145c3a3400d80021cd42e28089000e1cc41798753006600c401a86390c6618f431d86630dce33c433f8627013e1d1c20785ff0e7e1d0c6b684730e821c3c02d81a50aae1d2c3a783d70e7500060008737000e1cc4019800d0c6619fc71b8cd30e710036011875300021cdc04480070e620bcc0198031006a126c23981290256059404e8d0106021ce40068fef0de61a1c3a087211abe341c39f847b093a17641f98437084631f42fe8cc301f9000604480070e620bcc3a98033006217fc3a18473007604a40958165013a08c439f80010156340439c801f012500063a98089000e1cc41798033006217fc3a18473007604ac04e812902ca08c4000843d1c2603dc07e849116323ec46ab8b52807718cc67886390dce18dc357863d01121d4c2ff874308e6001c39882f3006600dc6f1805b0e821d2c03a8735016a1d4c584873d0b8618ec04485ff0e8611cc00387311a021ce401d809280eb18ec003873100ea1d4a05ac09d0ea617fc3a18b0904e61cf42658e3d1d461cfa058c00500f102ae000803300621c9c39a86230e79001e0038022813f3a7439a400780021c9c0038001006600dc04f82ed05e21ce43a0873504ea378c36186e7015604443a540ab806e00d46db85350e8e14043a4409f815611cc0038753006600dc01887350e8217146f186c70d8a18f4343870f0c46027c78b873d0e4a1ce421e80b10e9607cc4a3873b0aa609f43a340b18ea600dc74f8092815711cc0038033006e00c43a08de30d8e18f4095809d1a1e340439b86f30e71001e000800700461c9c051874f01560d5439c801f0e7e0fcc15e40ab81461d3c01180010e4e001c39d8db30a9e1a8c353867f0156401c39c40ab88e600cc01a82ed05a6168438640a38bfa1d4a044c0010e4d008e011875280f700dc018847917a1008e2ff8742800f1d4c0008037006a17f42ff87430e4e1d2c3a784730a8a37cc37381050e6a0014291872880031d4c2ff80070002039439887430026008c3a081230e76155c238807b0e6a171478885fd0e9e0ab46d9407b84ea058a011c0130e6e1d0c0038731000200dc0118d050e4a11fc0c0873f1a121cf4541844e8047008c39a40758bfa06943a7402388ce00cc01b85fd0e9e06943628de28003004c0008007006600dc39887390e861cdc17582f71aba1a1434386c50e42378c683866f0e8211ec6d2873e8003001c019800108f6004c39887390e6e0bac6ae8d690cd9000639c80230002004c01a83010e6e0bdc62b405b806e00d42a585330b3a17c2011c05b004601d40558131000204bc01a8013060230045cd8301006a037c392843718a901d60008031006a016c10f8b6280b700340098736801b0bdc39c4001800e07f400380751e4a000476d87490622311a000c007004600042fe816d0a7201d41ec8ed3022900062fe800d0002008c7a480a3006217cc5bb400d800214e40038075004604c4097807b0bfa1d0c552800d00b6022409781311a4203dc46c8ed302ad022621b808880b704bc792805b01131a6c044400d8a7201d42fe8aa51e4a12740588089016a3a3c0068b9517be0354392400d8bca00342ae8748816b02d42f2800d0a1a1d2205ac0f70026393a058c49d00b610dc118830111c1016e6c38a2d15ea07843a4855d10ad000629c800700ea3c9401181170002016c3a180ab016204c4097807b0bfa2a9405a849d1742318c64a84371b0e2c5c0e880df0c3102d634d874e8163008c05585d9000e1d0c29c80750062) (ReplayFast.packedGroup 6 0x180c7f58357193a03320b9c03d0c0600bc072810906ce3faa0b8c027024505a607f88d7021504de01780e5030204da01ec0b100790586276804c82a711a43f1413f802604ea09bc10b027102ce017814480a3042c09c802f00a224140e0405182a600bc09f80b5095e04dc0b080b300c605cc028416182e63c520a9c02f01ca04e609f818703810486300818e813f05fc0aa40818b521b6c1f580cc805f00bc262808104ea00f2040c4c5005e0a2401ec0df02c500be09084c501aa02040ab803d021605dc301802f05c63b0417081e50b7616d42dc81c1016a0d5c188847b1042373c0f886e702aa13e438e85cf1c19020601e810b03e60b8c0178602807b00f40df808103e60b8c017818e8103048401e84c501aa055c09c802f1e0a020404f83590315027e782816305c6079476084bd1b9e055404f8034827306fc0c7403d807a180a04dc467000d00f607f803d031600f40c0802f098a03540c8815302ae12f409c86c10d861b9c0e281e51b760b7c0b1808104ee07b404d815482a711fc01781c312663e340f883570ab2172c4178de282730d646f1898d141a06840b889c680d304c403480b4824300f430140b385ca0b8c0b0826880d3054c0b4806c807b012c2fe802f035a00f47828a67020e23aa01ec34b0406012c0d68069007a3b9c5338121163901a602581ad052201a4083813901662c72101c5fd0696382c02f400d81fe003203ac1e500ea3ff20fbc1f70341078618784f883bb280428489fa821304240f8418188ce11ac0c041cf86ae3fac0f841c78236045205ac45f0169070623180b483770d8405a418d86d202d20c3c36f016905ce1b280b482d3123405a4153891e02d2085c10b016904fe1fb80b482630fcc05a40878b8a021a001c0050005024e2fe80928017004c005400188de000207bc0790f5503be26280d48103180404040ab8cb639147154091812204cc23c80fb012204cc23c80ee8123077430080ab03ba0244591804c812302ac07b809101a903be00280ee821b001409841098a12035205fca7d02ad02ae01a84770265024605f81dc80f715540a2404984de09b409f404590f205ca017c02f0073009c055402f805e24ac102402f99a605a40f9815705b607943008049012200dc06a8039016a00bc0dd81ab039e3d0c2ac83570b360434791402f807202d4048804905b600bc0228136807318040f281f302ae0124048803701aa01ec16d802f007101ee22581c701f606ac80b40398896071c01b80d502ae04dc01c807b01f50246024860103e60b6c11f800500260c1c07381611d4e054c05a81090121054e4ed84608213055c225847f06e23244077c0270261012630081f305b600bc58e8049000a04a4049851f01a90246013814e8093012405a81c102ae00dc02f81ab01aa0a0c2a386fd0d5e035474a8124808b07cc01b82d705b608fc3008c07008a0204507886d065e058403683b5077203ba03dc4bd0a8e0d640e283211c3d00be0a9802f0c0201ec1bc8187021101ee03d823f042d01ee02682ff1341017e040805f00f60a0c0ab80d50a8e02040d5804903821c3437381e1092200f47ae8091071a0efc38081bc81230e2c28f809104ba04a2048c4bd0a8e166c37682168103020412f804c810305c40ab807b01aa151c1418013012202e407d81550322066c040847109ed02460b8807b01aa062c0c8808102ae0c840c680b507de042c0484033887600ca0fec50103e1037e15a80de81570ad40554075856a01d20fbc2b5055502de15a80b683eb0ad410141f1856a280a05cc2b5017107be15a89aa80af0ad402b41ed856a2742089c2b5022507ae15a822c80df0ad40374177856a05da0f0c2b51479077615a845a83b30ad437c40c5856a03120e9c2b519d5074615a9022839b0ad474441cb856a24ba0e4c2b51f31071e15a881483830ad449641bb856a14720d5c2b51f15069615a822483470ad43a841a1856a29ca0cdc2b5130d064615a89f4831f0ad4504418b856a27020c1c2b51475060615a8a2882df0ad441a4163856a23da0abc2b5140d055615a8952829f0ad442f414b856a229a0a4c2b511a1051e15a88bc828b0ad44484141856a21f209fc2b5127d04ee15a887682670ad44034131856a216a097c2b5116104b615a883882570ad441f4129856a2162091c2b51085047e15a885c82370fbc05a4117874602d204ace23128e0c9c76884b1012a166402e411588ba02d2088ceef016904260a98e5f07a903de28b801081db180400840df84f61804008851713f903666b48fde81af32dc2948ea481ab0aec0028182819b02044ee80cd13b2145c28089d6819b020428689dc810317f4040827e8177009c427407f860201fc05d8b39130211f462340c783720eb46d840bf85f6013205ec027108902d605a85fd13d202f428689e4817b140479789e90bfa02d2058c275016101d62ac855d00e902d60e98005004e2132058ce2f009902ae0028858814714342908a02803b007446640a1852a3dba003c47f000d027e372809b87d205fa049cdbd00f50246493887e8113009c0fa407f90ce276408d84e680f7035c10240378026081c28086bc806b009c424800500f21e740928035139e00dc4e4840f0bfe270c03989c70a1a0f2c4e5828d0312156410d89cc806f052c01ac035000a009c42440358bfa)) (q (ReplayFast.packedGroup 6 0x17042aa81e91636013c0ab400f800200e406a8331008a066c02181450aaa058c007811b033a007413f81ab009a02442e08053037a120402a8097097612f40f881570066092407d405581aa170401c81ab0122000419880450336010c0a285550026058c37e85ab0b5a027a029c5c10dfa33a421d8f91081a027418e8057050d003e000801d007209fc24283eb066201140cd8043028a06ac00985a901220354099815504da06742aa85c10e1a1bf40078ea50cea035c659866319d20d5c2ac815709720a1c2a1811d06850116000801d007209fc00982c903a601144458132808b004c164830103a6000400e803904fe06ac2d4804d01220354028843b008a11ec0888da310cd0116000801303a600742d480550002046c02280390356007400985a9012203542e08053203a03ea029c5c1031a055c2a38eab01d90146000801d04fe06f46af87190d02069c0b180fb1f5e03fc000811b0b8204440e0847b031a35242a38156806700640194037800200740fb4033803a046c0c68077001b06340e3400980ce342a000c001031e004c0048091001a00fc0e4803504f60744019814502aa246402980cc806700fc0098155001204cc0e485c50066024400685f10d0e00440cd80751fdd00ce0ab8009012200340f685c30266156c0288163035603ac38c803701020024048800103560744006803300f501460028523025100de05285c30e1e1acc73d8f650b4a07c4202831d1dbe00dc06a40098026014401f827b024a074c000819b007e09ec09b85c5001a063c0aa85cf00be062c23a80091cf61a1c2ac855b0aba34c40ab86ef03e1017e73480df0002180a027c18d098e36ac2a0855903ca0ba2000c601016e003401c8e47006a013c05c819b00e6064403c8001019a1a9438c82f705fa14bc02f866c809f00e401a8071001a00440e6804f019a0f9c30080731011020600981d280f7013c48c80cc80e301c401a400189ee0002038c32301dd017e07f847b010d008e0cb850b0192073c011400d80e20034013805f031e024c06a85530219017e01381450aae0432006c00d02c60204051808b0592004c0e9807b00be03542a38157037a049404c8323026611641428ef50d56055413f8ca5186e045a006c08b0592004c0e9807b00be03542a381570bda001401380b7023e053c1918ee505b215640068138814701ec045808100be03542a381570aaa17ac0a58147064602847f581f10976172c05180ab123616bc09783e5022e070423d80ff00260b242f681f50276036432140ab84e204fa051c5cb0bd60fa423f8e570b5e226435582cb032502861ab8f210319022e040860100be03542aa85eb0116052c0a081470646013c09783e719c212043558013194a1ad409d809b8142357a04cc09b009606341fd8390811700440cd408180e2063a03dc12100e3153406a805f9cd20392022c2a903810106188838d005f031c1ec401199a600440208043005e04cc01780d502ae151c0b185c1012206ac37e86af006a0c8c22c4017802e00d2021c0330c02004406a804102ae151c2e0802f0122007402181ab00be064407d8f330199010e0708d0080830114019c013005e00cc0f980410b7215041b39006808307cc6df8ddd119e085a019c01302ae063c2ad8033003a004406a84bd034a170401780910b52010c0028163035604cc08287070dfa3aa475286e7194a0d5c23d80ab008216ec04081148087004477d4033806600bc66981aa8067004c0c7801101aa055c25e81a50b8200bc048820105921c3438386fd0be21b9c3048ca519d21abc31e855b0cb63aa40f2803302c604cc28c803500820294143819f032a00dc17a82e301fe08ac093862f028601c40d1824d0086164a01bc5c11cf616947d54033800a09d405585cf02e100460588011002609ec01b807b0069004613d8037005e07242e2827b012229f40ab801100661a943838277067a1c6437084bf03e100460ab8545002100ce03d80350c0600cc026407b805e06ac0b1809100f604cc04580a50b72137418e82c280f702fc03d8162811729f40ab802f0356058c2e280910d4a1c1c38c86e1097e07f2043c131016901ee2a2844c809f014402740578b5607fa027c01302aa00fc13d801d03a200fc136827b022602440a2804f01f6021c6748287033a03ba027c145007e004c13d8113012239a406a819d00f6013a029c5510b8a09ec08980910dfa33a400e826d03a20a1c0ce80d50a02028a027c5c50dfa33a4143826d02a901062d5826b0b4e02aa01fc03902c5007604c81730039008e0bc8156803b0fb46f3809900ae055c4a38023000a1314027809901aa145c02080530116060c00e814902de00fc5ae408b898a02640bb810880af015c04c804f0289015e04c816b0132024426280d5097a151c0278023000a015c0ff819d02c5010626280990212004c67c81668047026400984c50082055c06a851f0246013c09683ed1bfe103404e831d0046022c095404f928e0264262804e82ef15b40d441738866013202bc057007a044a008c27b002104de05c802f0399039601380e5021b043407d40e58aa603ba059c47f0e0102c6669816280a3131401ec02f007a039408480510b6a180c2638feb0ada0c4427c4051816603542aa802f016207342e0803d02e604dc028870f0d8a039408489090396) (ReplayFast.packedGroup 6 0x2e7c017803d899200e200bc023002d00ee01680230796005e018868d019a20144a882b10f5600f400b4031801a000c01b80f6803b000c0118f3e800f000c01d80070a2e2ca2003c02700460024016803b0796002c0b6801d0062000c02a8009005a00ec1e5801d0bde000c003851712fd001e00680230062002c02b815b00062b645cf810b02d2016c01e8037000e241a02dc023001a000c0428e4109920ea4020803880af012c6258085163900ee011801d000623d2018c00307b200ec005401d805a008c0048003003a3e044c88b0712a209b401883d9137e0f14005403192a2173c4fd8ad90096281425e803114a60e52018c15b006217bc19180071236042c06682a300d100762f7802d0046002400680030796002c1ec851716522e744bf8ad913f20624066801d006e02141cb40558cae187c2638119053e014e04781e28063025401a402d8012008c01640278012000c0db80270062008c019800910ae0f2c005815b005e06cc27e8d750aee2e7a018c009001a000c0138089036e00c4015803700e60334011801110ad00c60138852801b014c018800d00aa145c4fb40558a1a014e011800d00620772028c3cb13f5013e03c87a6809b000c07b404994020f2c4f7404582da35441f083ab022900c67a88030808701e407b87890796079a01fc5c3006900062988000807b278400040399f26000201bc437000100ce2eb80008063179c000402b887a0002005c001006600c4005843d006a10dc06683e7087e01cc01180370072004c01589508073004c0158199129900de00080310066002c21f8023044d00ce0008031001610f401a8437087e01cc011801b0a0200b64f9851713d9006e066801300360f9c015401b800203344a88949051a0624053400b8002332c00080230026002c019801d005a033464683351402253401b8c4912d6179c0eb85b10036162a01bc01d00260a4c14b8c7d17be05740684033800200c401a840f0046004c0668037191a0cd44a68039006632542c08cd1048a016a019c00100262534066803d18fa090c62482971fe200ca01ec0130be60a546498bdf02be034201cc01300d6039c63e8981052a0a4c5ef8c491c9e08bc65082e6806f39747258341192a324c07388e08017008c013801310a6210442b800b0aba312464a829705262f7c63e815d0cc100ce2ff89ee805700ac24086f6806300042fe8003000a00c43d2851701ed00c600180f7000a140428687a6805b0c24189402b8d6a3294240809a803f172c2e689d880230f2c0cc400f801e036c3e4400f8a2e1f1a002c0790007004c0048005004e213c000801102ca007c002802700561de421b800f000603f2008c001004e001400f802b0ef210dc2fe885719a60c0400480110006303c14580010bb20f2c1fa8c7c8057001400480bb003e007401a8cd3060201cc008800f00560274016833b02ca13c40d88131016a11ec25086d90d9e1694780402d8002034c6c180cb0bfa009c42b816d079630340718b008057003c0698cd30602004409e815100f9007e0a6801e804717f4000401f803e008c14780e90005008e067801f8046033400080050022007c0138779048200240398e39000a009c004884e804700040b28009000a009c00f87790482004400780f5013a213c01a8e330199007e002802d0022002406980dd00fa0cec0c280ad0885003e1a88a45001d00466698013000a02f2007c28f0002103c2ff8cd30026001432980f1005617f42f38ccb00c2019433b85b302060954087834100fe02d2006cccb000100262ff8001801234ac000400981aa002428b818e8013003406a85c10002007406680090316154c0078091002207ac79986010321003e0008161001a0044004818b00020074066819108e20f140408344801b0354004818b0aa6000400e80cd0b82003401e819b018a003c0c8847109ee02da007c045001b051406a80090316154c2e08091026601bc0068005025208440c783210045003606a8009031600340a2806f02c603540ce800102660244004818b0aa6170406081e5001e014c026400f81aa00240c585530b8202443838cf10002007406685bb02361fbc242805507020402006c06f0122154c000801d019a170479981908013003c06a85c100020074018804f001200e40d5800d019a06440a28555006500360098011006200e40d5816300020074027800903960964048800f01aa17042d4803703a60c0402483eb18ee015c15283111fd62b3c0ab4009807e002466980508013000401f80430236013c018801d03b2063400681c10cee002400f871a80a300c4000803f008601bc04880d50b821a9435b804f02c606f4000803f0086046c0188091001e035400e8145019a12047378ed7012d00fe01f827b006207ac027809101aa000400e8013033616a40e9805080af013c301405581aa1704000801d019a04cc653819a809f000420f804c806300c40008bb302c501160b080008067364c35c86708063037c01e819b0002007406681ef032201140a2808101aa09bc2e6803100660422022c191007a066c000801d019a012c00981d3006201340ac81e501520b1c12e8e96801f00fc000800f009a02a401e801303a600742d480d504f607bc02480df04fe066c0de8d5f00621c6434081a71f5e03ec07f833503e200cc56581448067))) (q (q (ReplayFast.packedGroup 4 0x24013802d000e005c00d83bf0796299c00181b5004600cc0068443003a008401780310072078c0788025026a03fc000838d003201b4083833e80330d5c00c81bb059a054c15f8a40800300cc3848fdd20020e3c00040398c7e24541328d29015e344a018c02303b6077c0468264805f06bc82584fc80430c24020401d80460034079817b02ea078c48a8d1f03bd006e00b8023001200cc013800b003600bc711825b03aa078402e401b8012008c005815b002e009c0068003002a006c01b80850042078a00dc023001600240ad801502da000c0da8073004e001c016802f00a601b41d88019007216dc02282cd0165005e003802d0046002400b801d007601cc01e8035004600c400d403d8012008c01680070076145c001803f00e6003401e803702fa1bfc066403b801a000c015803b0a2e00f603c87a480770034015804c803b003400183cb13f600740158042803b0f2c01a80730062223c19180030aaa202406183e7033a08a200bc02d0046005c02880270012002c02b80230012002c017815b173e00f200bc01d002e0024006802b0046000c021401d80aa00b40198003002e0efc01a8323003a02847ee838c803b00ec00e40178012009c0058057003a145c00b4057804600cc1d9822080ab008c004834b003a00ec005815b0696) (ReplayFast.packedGroup 3 0xd2002c0050046002a001c003001a00ac00280010f4a1424027400b8002003a003c3e7000612ec191850519c223d42e986aa800300b4004802300020f6400583c501f100060138009002e00040038015064e3b4200ac033004e000400b8009000e012c0dc800d0056008c0ad808500b639045cf83b11aea10241a581f8800f00340158023000e056c00a81e303f6020a003c00d0056008c00180430015000600b802700460024006800300360efc5338001006e001c03180471a260ea402c824f03c5001e00680370046000c003802915d60ea40f181af049d001e0068037077e008c1ca8d8703c6099411b8aea8003)) (q (ReplayFast.packedGroup 1 0x24011800b000200340028037003e000c0398007001e01244fb83231bd5003e2408011066a003c4fd400793de27b40038948801f0c8c676400b8006) (ReplayFast.packedGroup 0 0x13098a00340028037019a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25512 : (runProg 6 (evenMask 217) (s25512,get4 s25512 0) p25512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h52 h63 h64 h82 h94 h96 h97 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4986 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,(R (R Z5644 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z2159 u44 44),Z7425,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z5237 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1299 28),Z5817,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u63 Z2407 63),Z7790,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3591⟩,⟨⟨Z602,Z5369,Z602,Z602⟩,⟨(R (R Z1601 u96 96) u127 127),Z6851,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R Z2664 u116 116),Z3861⟩,⟨⟨(R Z805 u96 96),(R (R Z5516 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1948,Z7019,Z1948,Z1948⟩,(R Z2876 u127 127),Z4776⟩⟩,⟨⟨⟨Z141,Z5029,Z141,Z141⟩,⟨(R u7 Z1132 7),Z5732,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,(R Z7498 u82 82),Z2224,Z2224⟩,Z3386⟩,⟨⟨Z453,Z5272,Z453,Z453⟩,⟨Z1384,Z5853,Z1384,Z1384⟩,(R (R Z2477 u44 44) u64 64),Z3670⟩,⟨⟨Z663,Z5391,Z663,Z663⟩,⟨(R u36 Z1724 36),(R Z6887 u82 82),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u52 (R u36 Z2683 36) 52),Z3886⟩,⟨⟨Z885,Z5573,Z885,Z885⟩,⟨(R u7 Z1992 7),Z7166,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2937 57),(R (R Z4830 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,(R (R Z5089 u32 32) u96 96),Z268,Z268⟩,⟨(R u71 Z1171 71),Z5758,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2289 u100 100),Z7602,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3470⟩,⟨⟨Z518,Z5299,Z518,Z518⟩,⟨(R u28 Z1414 28),Z6633,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u121 Z2535 121),Z3737⟩,⟨⟨(R u7 Z710 7),(R (R Z5432 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6911,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u28 Z975 28),(R (R Z5606 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z2035 36),Z7227,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u62 (R u57 Z2970 57) 62),Z4877⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5178,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1227,Z5779,Z1227,Z1227⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7723 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3521⟩,⟨⟨(R u28 Z560 28),Z5336,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6761,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2613,Z3801⟩,⟨⟨(R u71 Z751 71),Z5467,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,Z6968,Z1899,Z1899⟩,(R u63 Z2834 63),Z4635⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R (R Z5625 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2081 u100 100),Z7291,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3060 121),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5002,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R Z5650 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2166,Z7453,Z2166,Z2166⟩,Z3335⟩,⟨⟨(R u71 Z364 71),(R (R Z5241 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z5830,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2423,(R Z7799 u44 44),Z2423,Z2423⟩,Z3606⟩,⟨⟨Z629,Z5374,Z629,Z629⟩,⟨(R u97 (R u65 Z1689 65) 97),Z6857,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,(R u52 (R u36 Z2669 36) 52),Z3874⟩,⟨⟨(R Z809 u96 96),Z5540,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1957,Z7026,Z1957,Z1957⟩,(R u52 Z2884 52),(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5039,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u7 Z1141 7),Z5736,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2239,(R Z7531 u82 82),Z2239,Z2239⟩,Z3424⟩,⟨⟨Z479,Z5277,Z479,Z479⟩,⟨(R Z1390 u92 92),Z5858,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u128 Z2486 128),Z3677⟩,⟨⟨Z676,Z5395,Z676,Z676⟩,⟨(R u97 Z1744 97),Z6892,(R u97 Z1744 97),(R u97 Z1744 97)⟩,Z2731,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨Z941,Z5579,Z941,Z941⟩,⟨(R u7 Z1997 7),Z7176,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57),(R (R Z4834 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z5117 u32 32) u96 96),Z289,Z289⟩,⟨Z1182,Z5764,Z1182,Z1182⟩,⟨(R Z2294 u100 100),(R Z7623 u44 44),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3488⟩,⟨⟨Z538,Z5304,Z538,Z538⟩,⟨Z1447,Z6705,Z1447,Z1447⟩,(R u121 (R u97 Z2547 97) 121),Z3756⟩,⟨⟨(R u7 Z719 7),(R (R Z5436 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6920,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u62 Z2780 62),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R u28 Z981 28),(R (R Z5611 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2044,Z7260,Z2044,Z2044⟩,(R u63 (R u57 Z3019 57) 63),Z4891⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5190,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u96 96),Z5784,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u62 Z2354 62),Z7769,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3545⟩,⟨⟨Z576,(R (R Z5343 u32 32) u96 96),Z576,Z576⟩,⟨(R u62 Z1507 62),Z6788,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2632,Z3808⟩,⟨⟨Z771,Z5494,Z771,Z771⟩,⟨Z1905,(R Z6978 u44 44),Z1905,Z1905⟩,(R u63 Z2843 63),Z4683⟩,⟨⟨Z1032,(R (R Z5629 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z7338,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3190 62),(R (R Z4953 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5009,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z5712,Z1102,Z1102⟩,⟨(R (R Z2187 u110 110) u122 122),Z7458,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3355⟩,⟨⟨(R u71 Z368 71),(R (R Z5245 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,Z5839,Z1341,Z1341⟩,⟨(R Z2448 u127 127),Z7834,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3613⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5378,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1698 65) 97),(R Z6865 u44 44),(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,(R u52 Z2675 52),Z3878⟩,⟨⟨(R u1 Z823 1),Z5547,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7044,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u52 Z2897 52),Z4811⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5045,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5741,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2271,(R Z7536 u82 82),Z2271,Z2271⟩,Z3430⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z5283,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u28 Z1397 28),Z5866,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u128 Z2497 128),Z3712⟩,⟨⟨Z683,Z5401,Z683,Z683⟩,⟨Z1765,Z6896,Z1765,Z1765⟩,(R Z2743 u61 61),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z952,(R (R Z5598 u32 32) u96 96),Z952,Z952⟩,⟨(R u71 Z2013 71),Z7199,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2955 121),Z4853⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z5121 u32 32) u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1207 u32 32),Z5769,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2318 u61 61),Z7654,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3498⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5310,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R Z1470 u61 61),Z6725,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u52 Z2573 52),Z3760⟩,⟨⟨(R u71 Z736 71),(R (R Z5440 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1831 36),(R Z6928 u44 44),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u62 Z2787 62),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨(R u28 Z987 28),(R (R Z5615 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2059,Z7265,Z2059,Z2059⟩,(R u57 Z3032 57),Z4899⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5204,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5796,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2362 62),Z7775,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3550⟩,⟨⟨Z587,(R (R Z5347 u32 32) u96 96),Z587,Z587⟩,⟨(R u62 Z1519 62),(R Z6801 u82 82),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2656,Z3825⟩,⟨⟨(R Z782 u32 32),Z5501,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1921 u69 69),(R Z6988 u44 44),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2855,Z4745⟩,⟨⟨Z1053,(R (R Z5634 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u121 (R u97 Z2117 97) 121),Z7365,(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4975⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5722,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2210 u44 44),Z7487,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3375⟩,⟨⟨(R u1 Z389 1),Z5264,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1350 28),Z5845,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R Z2453 u127 127),Z3647⟩,⟨⟨Z654,Z5383,Z654,Z654⟩,⟨(R u97 (R u65 Z1704 65) 97),Z6882,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,(R u52 Z2679 52),Z3882⟩,⟨⟨Z879,Z5566,Z879,Z879⟩,⟨(R u7 Z1981 7),Z7081,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u128 Z2924 128),Z4824⟩⟩,⟨⟨⟨Z247,Z5071,Z247,Z247⟩,⟨(R u71 Z1163 71),Z5748,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2280,(R Z7584 u44 44),Z2280,Z2280⟩,Z3455⟩,⟨⟨Z493,Z5292,Z493,Z493⟩,⟨(R u28 Z1404 28),Z6273,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2507,Z3719⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5410,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1791 u33 33),(R Z6903 u82 82),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2764,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z5602 u32 32) u96 96),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u71 Z2021 71),(R Z7206 u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121),Z4869⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5125 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1215,Z5774,Z1215,Z1215⟩,⟨Z2336,Z7659,Z2336,Z2336⟩,Z3505⟩,⟨⟨Z551,Z5325,Z551,Z551⟩,⟨Z1485,Z6756,Z1485,Z1485⟩,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z3776⟩,⟨⟨(R u71 Z745 71),Z5458,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z6945,Z1879,Z1879⟩,Z2825,Z4539⟩,⟨⟨(R (R Z1017 u82 82) u92 92),(R (R Z5620 u32 32) u96 96),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R Z2077 u100 100),Z7269,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3047 121),Z4927⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5222 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5809,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u62 Z2368 62),Z7781,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3583⟩,⟨⟨(R Z596 u92 92),Z5363,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u63 Z1569 63),(R Z6814 u44 44),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R Z2660 u116 116),Z3835⟩,⟨⟨Z791,(R (R Z5512 u32 32) u96 96),Z791,Z791⟩,⟨Z1931,(R Z7005 u44 44),Z1931,Z1931⟩,Z2864,(R (R Z4755 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R (R Z5639 u32 32) u96 96),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2136,(R Z7373 u44 44),Z2136,Z2136⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4982 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4987 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R (R Z5645 u32 32) u96 96),Z1077,Z1077⟩,⟨(R Z2160 u44 44),Z7435,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,⟨⟨(R u71 Z361 71),(R (R Z5238 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1300 28),Z5821,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u63 Z2409 63),(R Z7791 u44 44),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3594⟩,⟨⟨Z605,Z5370,Z605,Z605⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6852 u44 44),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2665,Z3866⟩,⟨⟨Z806,(R (R Z5517 u32 32) u96 96),Z806,Z806⟩,⟨Z1949,Z7022,Z1949,Z1949⟩,(R Z2877 u127 127),Z4777⟩⟩,⟨⟨⟨Z162,Z5030,Z162,Z162⟩,⟨(R u7 Z1135 7),Z5733,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2236,(R (R Z7508 u44 44) u82 82),Z2236,Z2236⟩,Z3388⟩,⟨⟨Z456,Z5273,Z456,Z456⟩,⟨Z1387,Z5854,Z1387,Z1387⟩,(R Z2478 u64 64),Z3671⟩,⟨⟨Z664,Z5392,Z664,Z664⟩,⟨(R u36 Z1726 36),Z6888,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u52 (R u36 Z2685 36) 52),(R (R Z3997 u32 32) u96 96)⟩,⟨⟨Z890,Z5574,Z890,Z890⟩,⟨(R u7 Z1993 7),(R Z7167 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57),(R (R Z4831 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z5100,Z270,Z270⟩,⟨(R u71 Z1172 71),Z5759,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2290 u100 100),Z7604,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3471⟩,⟨⟨Z525,Z5300,Z525,Z525⟩,⟨(R (R u28 Z1415 28) u32 32),Z6653,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R u121 Z2538 121),Z3738⟩,⟨⟨(R u7 Z713 7),(R (R Z5433 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1819 36),Z6912,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2771 u125 125),(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R u52 Z977 52),(R (R Z5608 u32 32) u96 96),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2038,Z7232,Z2038,Z2038⟩,(R u62 (R u57 Z2971 57) 62),Z4881⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5180,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1230 u96 96),Z5780,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7726,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R u28 Z563 28),Z5338,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6784,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u52 Z2619 52),Z3803⟩,⟨⟨Z754,Z5470,Z754,Z754⟩,⟨Z1900,Z6973,Z1900,Z1900⟩,(R u63 Z2836 63),Z4659⟩,⟨⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R Z5626 u32 32) u96 96),(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R Z2082 u100 100),Z7298,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3071,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5005,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1098,Z5709,Z1098,Z1098⟩,⟨Z2177,Z7454,Z2177,Z2177⟩,Z3351⟩,⟨⟨(R u71 Z365 71),(R (R Z5242 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5833,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2428,(R Z7808 u44 44),Z2428,Z2428⟩,Z3609⟩,⟨⟨Z635,Z5375,Z635,Z635⟩,⟨(R u97 (R u65 Z1692 65) 97),Z6858,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,(R u52 Z2670 52),Z3875⟩,⟨⟨(R Z810 u96 96),Z5542,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1963,Z7030,Z1963,Z1963⟩,(R u52 Z2885 52),Z4796⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z5040,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u7 Z1143 7),Z5738,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2240,(R Z7532 u82 82),Z2240,Z2240⟩,Z3425⟩,⟨⟨Z482,Z5279,Z482,Z482⟩,⟨(R Z1391 u92 92),Z5860,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u128 Z2488 128),Z3707⟩,⟨⟨Z677,Z5397,Z677,Z677⟩,⟨(R u97 Z1746 97),Z6893,(R u97 Z1746 97),(R u97 Z1746 97)⟩,Z2735,Z4177⟩,⟨⟨Z942,Z5581,Z942,Z942⟩,⟨(R u71 Z2007 71),Z7179,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57),(R (R Z4835 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,(R (R Z5118 u32 32) u96 96),Z293,Z293⟩,⟨Z1195,Z5765,Z1195,Z1195⟩,⟨Z2295,Z7631,Z2295,Z2295⟩,Z3489⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5305,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1459,Z6713,Z1459,Z1459⟩,(R u121 (R u97 Z2550 97) 121),Z3757⟩,⟨⟨(R u7 Z722 7),(R (R Z5437 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1825 36),Z6921,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u62 Z2781 62),(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R u28 Z984 28),(R (R Z5612 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z2047 36),(R Z7261 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 (R u57 Z3029 57) 63),Z4892⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5195 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5786,Z1235,Z1235⟩,⟨(R u62 Z2356 62),Z7771,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3546⟩,⟨⟨Z581,(R (R Z5344 u32 32) u96 96),Z581,Z581⟩,⟨(R u62 Z1509 62),(R Z6789 u44 44),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2651,Z3809⟩,⟨⟨Z773,Z5496,Z773,Z773⟩,⟨(R u97 Z1908 97),Z6979,(R u97 Z1908 97),(R u97 Z1908 97)⟩,Z2848,Z4734⟩,⟨⟨Z1044,(R (R Z5630 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u57 Z2095 57),Z7342,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3191 62),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5010,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5713,Z1105,Z1105⟩,⟨(R (R Z2188 u110 110) u122 122),Z7460,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3357⟩,⟨⟨(R u71 Z369 71),Z5258,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1346 28),Z5840,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2450 u127 127),(R Z7843 u44 44),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3620⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z5379,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1700 65) 97),Z6869,(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,(R u52 (R u36 Z2676 36) 52),Z3879⟩,⟨⟨Z869,Z5548,Z869,Z869⟩,⟨(R (R Z1975 u110 110) u118 118),Z7073,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z2902 u64 64),(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5052,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5744,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2272,(R Z7543 u82 82),Z2272,Z2272⟩,Z3451⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z5286,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u28 Z1398 28),Z5869,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u128 Z2499 128),Z3713⟩,⟨⟨(R Z699 u94 94),Z5404,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1771 36),(R Z6897 u44 44),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R Z2744 u61 61),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R (R Z5599 u32 32) u96 96),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u71 Z2016 71),(R Z7202 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2956 121),Z4856⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5122 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1208 u32 32),Z5770,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2319 u61 61),Z7655,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3500⟩,⟨⟨Z546,(R (R Z5314 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1472 u61 61),Z6726,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u52 Z2576 52),Z3762⟩,⟨⟨(R u71 Z739 71),(R (R Z5441 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6929,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u62 Z2789 62),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨(R u52 (R u28 Z988 28) 52),(R (R Z5617 u32 32) u96 96),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z2070,Z7266,Z2070,Z2070⟩,(R u57 Z3033 57),Z4901⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5206,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),Z5800,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 Z2364 62),Z7777,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3563⟩,⟨⟨Z590,(R (R Z5348 u32 32) u96 96),Z590,Z590⟩,⟨(R u62 Z1520 62),(R (R Z6802 u44 44) u82 82),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2657,Z3829⟩,⟨⟨(R Z783 u32 32),Z5504,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1924,Z7001,Z1924,Z1924⟩,Z2857,Z4748⟩,⟨⟨Z1058,(R (R Z5635 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u121 Z2121 121),(R Z7366 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u63 Z3231 63),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5017,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5723,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R Z2212 u44 44),(R Z7490 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3382⟩,⟨⟨(R u1 Z398 1),Z5265,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1351 28),Z5847,(R u28 Z1351 28),(R u28 Z1351 28)⟩,Z2454,Z3651⟩,⟨⟨Z655,Z5387,Z655,Z655⟩,⟨(R u97 Z1706 97),Z6884,(R u97 Z1706 97),(R u97 Z1706 97)⟩,(R u52 (R u36 Z2680 36) 52),Z3883⟩,⟨⟨Z881,Z5569,Z881,Z881⟩,⟨(R u7 Z1986 7),Z7109,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2927 u116 116) u118 118),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨Z262,(R (R Z5075 u32 32) u96 96),Z262,Z262⟩,⟨(R u71 Z1165 71),Z5750,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2281,Z7597,Z2281,Z2281⟩,Z3456⟩,⟨⟨Z503,Z5294,Z503,Z503⟩,⟨(R u28 Z1408 28),Z6329,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u57 Z2509 57),Z3722⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5412,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u97 Z1802 97),Z6905,(R u97 Z1802 97),(R u97 Z1802 97)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z970,(R (R Z5603 u32 32) u96 96),Z970,Z970⟩,⟨(R u71 Z2022 71),(R Z7212 u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2963 121),Z4870⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5146,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1220,Z5775,Z1220,Z1220⟩,⟨Z2339,(R Z7701 u44 44),Z2339,Z2339⟩,Z3506⟩,⟨⟨(R u28 Z552 28),(R (R Z5327 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1487,Z6757,Z1487,Z1487⟩,(R (R (R Z2610 u82 82) u116 116) u122 122),Z3778⟩,⟨⟨(R u71 Z746 71),Z5459,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1894 u33 33),(R Z6950 u82 82),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u63 Z2827 63),Z4607⟩,⟨⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R Z5621 u32 32) u96 96),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R Z2078 u100 100),Z7273,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3048 121),Z4933⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5231,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,Z5811,Z1288,Z1288⟩,⟨Z2401,(R Z7783 u44 44),Z2401,Z2401⟩,Z3585⟩,⟨⟨(R Z597 u92 92),Z5365,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1574 u32 32),(R Z6835 u44 44),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2661 u116 116),Z3837⟩,⟨⟨Z795,(R (R Z5513 u32 32) u96 96),Z795,Z795⟩,⟨Z1937,Z7006,Z1937,Z1937⟩,(R Z2872 u127 127),Z4759⟩,⟨⟨(R Z1073 u69 69),(R (R Z5640 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2145,Z7389,Z2145,Z2145⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4983 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4988 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,(R (R Z5647 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2161,Z7439,Z2161,Z2161⟩,Z3319⟩,⟨⟨(R u71 Z362 71),(R (R Z5239 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1302 28),Z5825,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2413 63),(R Z7793 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3595⟩,⟨⟨Z609,Z5371,Z609,Z609⟩,⟨(R (R Z1603 u96 96) u127 127),Z6853,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u52 Z2667 52),Z3868⟩,⟨⟨(R Z807 u96 96),(R (R Z5518 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1951,(R Z7023 u44 44),Z1951,Z1951⟩,Z2878,Z4778⟩⟩,⟨⟨⟨Z184,Z5034,Z184,Z184⟩,⟨(R u7 Z1137 7),Z5734,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2237,(R Z7513 u82 82),Z2237,Z2237⟩,Z3390⟩,⟨⟨Z459,Z5274,Z459,Z459⟩,⟨(R Z1388 u92 92),Z5855,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2480 u44 44) u64 64),Z3672⟩,⟨⟨Z669,Z5393,Z669,Z669⟩,⟨Z1729,Z6889,Z1729,Z1729⟩,(R u52 (R u36 Z2686 36) 52),(R (R Z3999 u32 32) u96 96)⟩,⟨⟨Z938,Z5575,Z938,Z938⟩,⟨(R u7 Z1995 7),Z7171,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2940 57),(R (R Z4832 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,(R (R Z5102 u32 32) u96 96),Z287,Z287⟩,⟨(R u71 Z1174 71),Z5761,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2292 u100 100),(R Z7608 u44 44),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3472⟩,⟨⟨Z526,Z5301,Z526,Z526⟩,⟨(R u28 Z1418 28),Z6677,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u121 (R u97 Z2541 97) 121),Z3739⟩,⟨⟨(R u7 Z714 7),(R (R Z5434 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6917,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u62 Z2774 62),(R (R Z4445 u32 32) u96 96)⟩,⟨⟨(R u28 Z978 28),(R (R Z5609 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z2041 36),Z7239,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u62 (R u57 Z2972 57) 62),Z4886⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5181,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u96 96),Z5781,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2347 u125 125),(R Z7729 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3533⟩,⟨⟨Z573,(R (R Z5341 u32 32) u96 96),Z573,Z573⟩,⟨(R (R Z1498 u94 94) u125 125),Z6785,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u52 Z2620 52),Z3805⟩,⟨⟨Z758,Z5479,Z758,Z758⟩,⟨(R u97 Z1902 97),Z6975,(R u97 Z1902 97),(R u97 Z1902 97)⟩,Z2837,Z4663⟩,⟨⟨Z1023,(R (R Z5627 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2083,(R Z7317 u82 82),Z2083,Z2083⟩,(R u128 Z3103 128),Z4948⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5006,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1100,Z5710,Z1100,Z1100⟩,⟨(R (R Z2183 u110 110) u122 122),Z7456,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3352⟩,⟨⟨(R u71 Z366 71),(R (R Z5243 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5835,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2438,(R Z7823 u44 44),Z2438,Z2438⟩,Z3610⟩,⟨⟨Z641,Z5376,Z641,Z641⟩,⟨(R u97 (R u65 Z1694 65) 97),(R Z6859 u44 44),(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,(R u52 (R u36 Z2672 36) 52),Z3876⟩,⟨⟨(R u1 Z814 1),Z5544,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7033 u44 44),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2888,(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z5042,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u7 Z1145 7),Z5739,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2241,(R Z7534 u82 82),Z2241,Z2241⟩,Z3427⟩,⟨⟨Z485,Z5281,Z485,Z485⟩,⟨(R Z1392 u92 92),Z5863,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2489,Z3708⟩,⟨⟨Z679,Z5398,Z679,Z679⟩,⟨Z1755,Z6894,Z1755,Z1755⟩,(R Z2740 u61 61),Z4179⟩,⟨⟨Z948,Z5582,Z948,Z948⟩,⟨(R u71 Z2010 71),Z7193,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57),(R (R Z4836 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5119 u32 32) u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1203 u32 32),Z5766,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2310,(R Z7639 u44 44),Z2310,Z2310⟩,Z3491⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z5307,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1461,Z6715,Z1461,Z1461⟩,Z2560,Z3758⟩,⟨⟨(R u7 Z723 7),(R (R Z5438 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6923,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u62 Z2783 62),(R (R Z4457 u32 32) u96 96)⟩,⟨⟨(R u52 (R u28 Z985 28) 52),(R (R Z5613 u32 32) u96 96),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u36 Z2048 36),Z7262,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u63 (R u57 Z3030 57) 63),Z4895⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5197,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u57 Z1239 57),Z5790,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2358 62),(R Z7772 u44 44),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3547⟩,⟨⟨Z583,(R (R Z5345 u32 32) u96 96),Z583,Z583⟩,⟨(R u62 Z1510 62),Z6790,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2652,Z3823⟩,⟨⟨(R Z779 u32 32),Z5497,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u97 Z1909 97),Z6981,(R u97 Z1909 97),(R u97 Z1909 97)⟩,Z2852,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z1046,(R (R Z5632 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u121 Z2112 121),Z7350,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z3192 62),(R (R Z4966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5013,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5714,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2189,Z7465,Z2189,Z2189⟩,Z3372⟩,⟨⟨(R u71 Z370 71),Z5262,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1347 28),Z5841,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2451 u127 127),(R Z7845 u44 44),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3644⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5380,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1701 65) 97),(R Z6874 u44 44),(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,(R u52 Z2677 52),Z3880⟩,⟨⟨Z873,Z5549,Z873,Z873⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7078 u44 44),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u128 Z2912 128),Z4820⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5054,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5745,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2275,(R Z7565 u82 82),Z2275,Z2275⟩,Z3452⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z5287,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u28 Z1402 28),Z6065,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u128 Z2500 128),Z3716⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5405,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u36 Z1773 36),Z6898,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2745 u61 61),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R (R Z5600 u32 32) u96 96),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u71 Z2018 71),(R Z7203 u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2957 121),Z4857⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z5123 u32 32) u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1209,Z5771,Z1209,Z1209⟩,⟨(R Z2320 u61 61),(R Z7656 u44 44),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3501⟩,⟨⟨Z547,Z5318,Z547,Z547⟩,⟨(R Z1473 u61 61),Z6739,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2585,Z3763⟩,⟨⟨(R u71 Z740 71),Z5454,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6931,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u62 Z2790 62),Z4523⟩,⟨⟨(R u52 (R u28 Z990 28) 52),(R (R Z5618 u32 32) u96 96),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z2071,Z7267,Z2071,Z2071⟩,(R u57 Z3034 57),(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5209 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z5804,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 Z2365 62),(R Z7778 u44 44),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3566⟩,⟨⟨(R Z593 u92 92),(R (R Z5349 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1553,Z6807,Z1553,Z1553⟩,Z2658,Z3830⟩,⟨⟨Z785,Z5506,Z785,Z785⟩,⟨Z1925,Z7003,Z1925,Z1925⟩,Z2858,Z4749⟩,⟨⟨Z1064,(R (R Z5636 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u121 (R u97 Z2123 97) 121),Z7367,(R u121 (R u97 Z2123 97) 121),(R u121 (R u97 Z2123 97) 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4980 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5725,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2220,(R Z7492 u82 82),Z2220,Z2220⟩,Z3384⟩,⟨⟨Z440,Z5266,Z440,Z440⟩,⟨Z1358,Z5848,Z1358,Z1358⟩,Z2463,Z3663⟩,⟨⟨Z657,Z5388,Z657,Z657⟩,⟨Z1712,Z6885,Z1712,Z1712⟩,(R u52 Z2681 52),Z3884⟩,⟨⟨Z882,Z5570,Z882,Z882⟩,⟨(R u7 Z1987 7),Z7149,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2935 57),(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨Z265,Z5080,Z265,Z265⟩,⟨(R u71 Z1167 71),Z5753,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2284,Z7598,Z2284,Z2284⟩,Z3458⟩,⟨⟨Z514,Z5296,Z514,Z514⟩,⟨(R u28 Z1409 28),Z6581,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u57 Z2512 57),Z3733⟩,⟨⟨Z705,Z5415,Z705,Z705⟩,⟨(R u97 Z1803 97),Z6906,(R u97 Z1803 97),(R u97 Z1803 97)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u28 Z972 28),(R (R Z5604 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2023 71),(R Z7223 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4874⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5155,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1221,Z5776,Z1221,Z1221⟩,⟨(R (R Z2342 u110 110) u125 125),Z7702,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3517⟩,⟨⟨(R u28 Z554 28),Z5330,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1490,Z6759,Z1490,Z1490⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z3780⟩,⟨⟨(R u71 Z748 71),Z5462,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1897 u33 33),(R (R Z6955 u44 44) u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u63 Z2830 63),Z4611⟩,⟨⟨(R (R Z1019 u82 82) u116 116),(R (R Z5622 u32 32) u96 96),(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨(R Z2079 u100 100),Z7278,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z3058 121),Z4935⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5233,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1289 28),Z5812,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2402,(R Z7787 u44 44),Z2402,Z2402⟩,Z3586⟩,⟨⟨(R Z598 u92 92),Z5367,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1590,Z6848,Z1590,Z1590⟩,(R Z2662 u116 116),Z3840⟩,⟨⟨Z797,(R (R Z5514 u32 32) u96 96),Z797,Z797⟩,⟨Z1942,Z7013,Z1942,Z1942⟩,(R Z2873 u127 127),Z4769⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R (R Z5641 u32 32) u96 96),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2154,Z7396,Z2154,Z2154⟩,(R u128 (R u126 Z3301 126) 128),(R (R Z4984 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4989 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R (R Z5648 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z2162 u44 44),Z7443,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3326⟩,⟨⟨(R u71 Z363 71),(R (R Z5240 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1313,Z5826,Z1313,Z1313⟩,⟨(R u63 Z2415 63),Z7798,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3596⟩,⟨⟨Z628,Z5373,Z628,Z628⟩,⟨(R (R Z1604 u96 96) u127 127),Z6856,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u52 Z2668 52),Z3873⟩,⟨⟨(R Z808 u96 96),(R (R Z5519 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1954,Z7024,Z1954,Z1954⟩,(R u52 Z2879 52),Z4782⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5036,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u7 Z1139 7),Z5735,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2238,(R (R Z7518 u44 44) u82 82),Z2238,Z2238⟩,Z3422⟩,⟨⟨Z478,Z5275,Z478,Z478⟩,⟨(R Z1389 u92 92),Z5857,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2485,Z3675⟩,⟨⟨Z675,Z5394,Z675,Z675⟩,⟨(R u97 Z1743 97),Z6890,(R u97 Z1743 97),(R u97 Z1743 97)⟩,Z2719,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z940,Z5578,Z940,Z940⟩,⟨(R u7 Z1996 7),Z7173,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2941 57),(R (R Z4833 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,(R (R Z5116 u32 32) u96 96),Z288,Z288⟩,⟨(R u71 Z1175 71),Z5762,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2293 u100 100),Z7615,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3473⟩,⟨⟨Z529,Z5303,Z529,Z529⟩,⟨(R (R u28 Z1419 28) u32 32),Z6685,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R u121 Z2544 121),Z3741⟩,⟨⟨(R u7 Z716 7),(R (R Z5435 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1822 36),Z6919,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u62 Z2777 62),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R u52 (R u28 Z979 28) 52),(R (R Z5610 u32 32) u96 96),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u36 Z2042 36),Z7258,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3018,Z4889⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5185,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u96 96),Z5783,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u62 Z2351 62),Z7731,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3534⟩,⟨⟨Z574,(R (R Z5342 u32 32) u96 96),Z574,Z574⟩,⟨(R Z1499 u125 125),Z6786,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u52 Z2623 52),Z3806⟩,⟨⟨Z762,Z5488,Z762,Z762⟩,⟨(R u97 Z1903 97),Z6976,(R u97 Z1903 97),(R u97 Z1903 97)⟩,(R u63 Z2839 63),Z4681⟩,⟨⟨Z1027,(R (R Z5628 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u57 Z2086 57),Z7332,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3121 u92 92) u116 116) u122 122),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5007,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1101,Z5711,Z1101,Z1101⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7457 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3353⟩,⟨⟨(R u71 Z367 71),(R (R Z5244 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z5838,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2440,Z7831,Z2440,Z2440⟩,Z3611⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5377,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1695 65) 97),Z6864,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,(R u52 (R u36 Z2674 36) 52),Z3877⟩,⟨⟨(R u1 Z817 1),Z5545,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1973 u118 118),Z7035,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u52 Z2890 52),Z4810⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z5044,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u7 Z1146 7),Z5740,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2269,(R (R Z7535 u44 44) u82 82),Z2269,Z2269⟩,Z3428⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z5282,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u28 Z1396 28),Z5864,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u128 Z2490 128),Z3710⟩,⟨⟨Z680,Z5399,Z680,Z680⟩,⟨(R (R Z1764 u66 66) u100 100),Z6895,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R Z2741 u61 61),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨Z950,Z5584,Z950,Z950⟩,⟨(R u71 Z2012 71),(R Z7198 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u57 Z2948 57) u61 61),Z4852⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z5120 u32 32) u96 96),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1205,Z5768,Z1205,Z1205⟩,⟨(R Z2316 u61 61),Z7652,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3495⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z5308,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R Z1469 u61 61),Z6723,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u52 Z2572 52),Z3759⟩,⟨⟨(R u71 Z733 71),(R (R Z5439 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6926,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u62 Z2786 62),(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R u52 Z986 52),(R (R Z5614 u32 32) u96 96),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2058,Z7264,Z2058,Z2058⟩,(R u63 (R u57 Z3031 57) 63),Z4896⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5198,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5794,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2360 62),Z7773,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3548⟩,⟨⟨Z585,(R (R Z5346 u32 32) u96 96),Z585,Z585⟩,⟨(R u62 Z1518 62),(R Z6793 u82 82),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2655,Z3824⟩,⟨⟨Z780,Z5500,Z780,Z780⟩,⟨(R u97 Z1914 97),Z6983,(R u97 Z1914 97),(R u97 Z1914 97)⟩,Z2854,Z4743⟩,⟨⟨Z1051,(R (R Z5633 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u121 Z2115 121),Z7362,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3193 62),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5014,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5715,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2207,Z7482,Z2207,Z2207⟩,Z3373⟩,⟨⟨Z386,Z5263,Z386,Z386⟩,⟨(R u28 Z1349 28),Z5844,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2452 u127 127),Z7847,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3645⟩,⟨⟨Z652,Z5382,Z652,Z652⟩,⟨(R u97 (R u65 Z1703 65) 97),Z6877,(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,(R u52 (R u36 Z2678 36) 52),Z3881⟩,⟨⟨Z877,Z5557,Z877,Z877⟩,⟨Z1977,Z7079,Z1977,Z1977⟩,Z2914,Z4823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5060 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5747,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2278,Z7572,Z2278,Z2278⟩,Z3454⟩,⟨⟨(R Z492 u66 66),Z5290,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u28 Z1403 28),Z6213,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2502 u110 110),Z3718⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5406,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1782,Z6900,Z1782,Z1782⟩,Z2761,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R (R Z5601 u32 32) u96 96),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u71 Z2019 71),(R Z7204 u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121),Z4868⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5124 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1212,Z5772,Z1212,Z1212⟩,⟨Z2334,Z7657,Z2334,Z2334⟩,Z3503⟩,⟨⟨(R u28 Z549 28),Z5324,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1484,Z6755,Z1484,Z1484⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3775⟩,⟨⟨(R u71 Z742 71),Z5457,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z6940,Z1871,Z1871⟩,(R u62 Z2792 62),Z4527⟩,⟨⟨Z1002,(R (R Z5619 u32 32) u96 96),Z1002,Z1002⟩,⟨Z2072,(R Z7268 u44 44),Z2072,Z2072⟩,(R u121 Z3046 121),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5220,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z5808,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2367 62),Z7779,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3568⟩,⟨⟨(R Z595 u92 92),(R (R Z5350 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u63 Z1566 63),Z6813,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2659,Z3833⟩,⟨⟨Z788,(R (R Z5511 u32 32) u96 96),Z788,Z788⟩,⟨Z1928,Z7004,Z1928,Z1928⟩,Z2863,Z4753⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R (R Z5638 u32 32) u96 96),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u121 (R u97 Z2126 97) 121),Z7369,(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4981 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5027,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z5730,Z1129,Z1129⟩,⟨Z2222,(R (R Z7497 u44 44) u82 82),Z2222,Z2222⟩,Z3385⟩,⟨⟨Z452,Z5271,Z452,Z452⟩,⟨Z1381,Z5850,Z1381,Z1381⟩,(R (R Z2475 u44 44) u64 64),Z3665⟩,⟨⟨Z658,Z5390,Z658,Z658⟩,⟨(R u36 Z1723 36),Z6886,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u52 (R u36 Z2682 36) 52),Z3885⟩,⟨⟨Z884,Z5572,Z884,Z884⟩,⟨(R u7 Z1990 7),(R Z7163 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2936 57),(R (R Z4829 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,Z5086,Z267,Z267⟩,⟨(R u71 Z1169 71),Z5754,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2287,(R Z7601 u44 44),Z2287,Z2287⟩,Z3469⟩,⟨⟨Z515,Z5298,Z515,Z515⟩,⟨(R u28 Z1410 28),Z6589,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u57 Z2518 57),Z3735⟩,⟨⟨(R u7 Z707 7),Z5429,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u97 Z1805 97),Z6909,(R u97 Z1805 97),(R u97 Z1805 97)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z973,(R (R Z5605 u32 32) u96 96),Z973,Z973⟩,⟨Z2030,Z7224,Z2030,Z2030⟩,(R u62 (R u57 Z2966 57) 62),Z4876⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5176,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1224,Z5777,Z1224,Z1224⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7708 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3519⟩,⟨⟨(R u28 Z558 28),Z5334,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6760 u44 44),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),Z3782⟩,⟨⟨(R u71 Z749 71),Z5466,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u97 Z1898 97),Z6965,(R u97 Z1898 97),(R u97 Z1898 97)⟩,(R u63 Z2833 63),Z4623⟩,⟨⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R Z5623 u32 32) u96 96),(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨Z2080,(R Z7283 u44 44),Z2080,Z2080⟩,(R u121 Z3059 121),(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5236 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1290 28),Z5814,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 Z2404 63),Z7788,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3589⟩,⟨⟨Z599,Z5368,Z599,Z599⟩,⟨Z1591,Z6849,Z1591,Z1591⟩,(R Z2663 u116 116),Z3854⟩,⟨⟨Z799,(R (R Z5515 u32 32) u96 96),Z799,Z799⟩,⟨Z1945,Z7016,Z1945,Z1945⟩,(R Z2875 u127 127),Z4770⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R (R Z5643 u32 32) u96 96),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z2157 u44 44),(R Z7408 u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u128 (R u126 Z3302 126) 128),(R (R Z4985 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25512 ok25512)
