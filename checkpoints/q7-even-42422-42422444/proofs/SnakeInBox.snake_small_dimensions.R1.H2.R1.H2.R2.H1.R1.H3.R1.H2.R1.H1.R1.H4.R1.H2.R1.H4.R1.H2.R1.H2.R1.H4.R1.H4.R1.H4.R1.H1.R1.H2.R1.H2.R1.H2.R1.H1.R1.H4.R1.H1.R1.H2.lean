import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s11471 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 129207314800843) (lf 116558434230356) (lf 7674593206973476683784)) (node (lf 11879456905) (lf 1777753) (lf 16644243528) (lf 8191120065332397817882)) (node (lf 15235113123) (lf 130857656139978) (lf 123152013983788) (lf 15235113123)) (node (lf 1107986125593821334) (lf 140203773386943) (lf 16643817544) (lf 1107986125593821334))) (node (node (lf 1409359877) (lf 14966989007) (lf 128655075401834) (lf 8560289124092278980616)) (node (lf 1220629) (lf 122610245066955) (lf 360476) (lf 8191237164420267802660)) (node (lf 401447) (lf 132507192090799) (lf 16644489288) (lf 401447)) (node (lf 13356277955) (lf 3359035) (lf 16644669516) (lf 13356277955))) (node (node (lf 1630343) (lf 132506252353741) (lf 1138788) (lf 7231844329804901122060)) (node (lf 88520954912905) (lf 139653010940110) (lf 14227767324) (lf 8560181070686570725444)) (node (lf 1400875) (lf 132507124957392) (lf 136355549462640) (lf 1400875)) (node (lf 112163408068740) (lf 3440987) (lf 139652607492186) (lf 112163408068740))) (node (node (lf 81605370723245044590002182) (lf 14698569875) (lf 116560447602772) (lf 6493992585651732906004)) (node (lf 15944730714125) (lf 13134568226422340206628) (lf 475180) (lf 15944730714125)) (node (lf 16040583343) (lf 135255098540210) (lf 13690830920) (lf 16040583343)) (node (lf 57729259986953) (lf 3457393) (lf 5682263782215928414216) (lf 57729259986953)))) (node (node (node (lf 1335429) (lf 8634058124478159274122) (lf 16644136988) (lf 8560081958509419560968)) (node (lf 14027202705) (lf 53332287332425) (lf 119856968794202) (lf 8191093047033168429088)) (node (lf 6778363941) (lf 7315742821) (lf 139646433263660) (lf 6778363941)) (node (lf 1564735) (lf 140203706269886) (lf 2031688) (lf 1564735))) (node (node (lf 13221568645) (lf 16040714443) (lf 1138746) (lf 6493920523659648335884)) (node (lf 116558434312338) (lf 122060489179290) (lf 12214632476) (lf 8560181053094384680996)) (node (lf 860199) (lf 140203773485231) (lf 1080980471016194132) (lf 860199)) (node (lf 13624729795) (lf 3457357) (lf 1117015867118059604) (lf 13624729795))) (node (node (lf 79174032212100) (lf 1080987069898670284) (lf 17046790270) (lf 6051225691885624573972)) (node (lf 720660063086346376) (lf 123710025179345) (lf 16643817500) (lf 8191327255104513048646)) (node (lf 128654337392778) (lf 974947) (lf 589882) (lf 128654337392778)) (node (lf 113263053914246) (lf 3490145) (lf 139653010145376) (lf 113263053914246))) (node (node (lf 1695889) (lf 1531272257522515988) (lf 1491096) (lf 7674584207470803320854)) (node (lf 10805780625) (lf 7584161893) (lf 116553870278700) (lf 10805780625)) (node (lf 131953275027600) (lf 17114783927) (lf 116554944118856) (lf 131953275027600)) (node (lf 57730333810761) (lf 3187075) (lf 7305586267904576503816) (lf 57730333810761)))) (node (node (node (lf 1597575) (lf 114912724082885) (lf 112162400985164) (lf 7674737322161552801800)) (node (lf 10134659219) (lf 136904298930329) (lf 1245284) (lf 8560036937906308562980)) (node (lf 1351812) (lf 7584194637) (lf 139654620758060) (lf 1351812)) (node (lf 140200551833775) (lf 3277079) (lf 116561923440716) (lf 140200551833775))) (node (node (lf 13221666949) (lf 1712209) (lf 128652189450312) (lf 6272586616372495335436)) (node (lf 83573018345606) (lf 8523620447) (lf 112155286896668) (lf 8560289139485441769508)) (node (lf 7046832165) (lf 1144045712696787118) (lf 15033876576) (lf 7046832165)) (node (lf 15235375299) (lf 3424597) (lf 139652204838996) (lf 15235375299))) (node (node (lf 352267) (lf 1728595) (lf 10201137180) (lf 7305604288900155785236)) (node (lf 972865490711117960) (lf 123709957996704) (lf 123157516910636) (lf 972865490711117960)) (node (lf 11879702699) (lf 811059) (lf 123152013983802) (lf 11879702699)) (node (lf 44535120453701) (lf 3424613) (lf 2031716) (lf 44535120453701))) (node (node (lf 1695919) (lf 119311307415701) (lf 10201137210) (lf 6272613645666841002010)) (node (lf 1335331) (lf 16644964585) (lf 112156897542188) (lf 1335331)) (node (lf 100067571941522) (lf 16712007896) (lf 119853479051336) (lf 100067571941522)) (node (lf 1663051) (lf 3441021) (lf 6125057697579801018376) (lf 1663051)))) (node (node (node (lf 1335443) (lf 114362968211596) (lf 123157517262944) (lf 7969930263337716285448)) (node (lf 12013723795) (lf 1794139) (lf 2031768) (lf 8191147092427720228900)) (node (lf 3288653861) (lf 7315497005) (lf 16644489274) (lf 3288653861)) (node (lf 12819243169) (lf 3375413) (lf 13691027532) (lf 12819243169))) (node (node (lf 581639) (lf 62128917192777) (lf 15033491552) (lf 8191048000041778364428)) (node (lf 84122774184073) (lf 140202833862863) (lf 128649974579228) (lf 8191291208715307974694)) (node (lf 401417) (lf 132507192074449) (lf 139650191573092) (lf 401417)) (node (lf 55531042054213) (lf 3408215) (lf 123159932829786) (lf 55531042054213))) (node (node (lf 1663115) (lf 14698586323) (lf 10201137196) (lf 6272613642368306118676)) (node (lf 14631002250) (lf 15772442819) (lf 16644489260) (lf 14631002250)) (node (lf 12819226795) (lf 2023603) (lf 136355548889146) (lf 12819226795)) (node (lf 57729796874311) (lf 3359083) (lf 1044925281758674980) (lf 57729796874311))) (node (node (lf 10805715085) (lf 118761551593620) (lf 116558433779784) (lf 6125057707475405668378)) (node (lf 11476983971) (lf 16644964585) (lf 14227767340) (lf 11476983971)) (node (lf 105015642742935) (lf 1007675) (lf 136354475016264) (lf 105015642742935)) (node (lf 129206509478091) (lf 3383707) (lf 7674584199774221926408) (lf 129206509478091))))) (node (node (node (node (lf 1106053) (lf 8043708269824413548682) (lf 1245319) (lf 8191102041038283653128)) (node (lf 14026940553) (lf 6510288981) (lf 14228324436) (lf 8560172040397571784730)) (node (lf 368677) (lf 130857656139946) (lf 136354475016236) (lf 368677)) (node (lf 1107989974220062870) (lf 140204243271902) (lf 139646433263688) (lf 1107989974220062870))) (node (node (lf 9463472261) (lf 16040730831) (lf 16644489351) (lf 6051198665889813790732)) (node (lf 5704491029) (lf 120410684874907) (lf 16643358748) (lf 8560172045895129923620)) (node (lf 3288653833) (lf 140203907735759) (lf 139650191573064) (lf 3288653833)) (node (lf 13624713411) (lf 3522875) (lf 1117024662674341964) (lf 13624713411))) (node (node (lf 84122371432581) (lf 123709085556881) (lf 2031751) (lf 7305631306099873546252)) (node (lf 119307817394325) (lf 139652943790286) (lf 123152013983772) (lf 8560226106682844512324)) (node (lf 58827831877675) (lf 132507124957360) (lf 119852807815226) (lf 58827831877675)) (node (lf 116561454579844) (lf 3490139) (lf 1144050659424714842) (lf 116561454579844))) (node (node (lf 1187979) (lf 981901281160872082) (lf 119858982486106) (lf 8191093040436098662420)) (node (lf 18143888187405) (lf 13134568226422339960868) (lf 16643473452) (lf 18143888187405)) (node (lf 7583703085) (lf 1040503) (lf 1080976068271767624) (lf 7583703085)) (node (lf 57729796874309) (lf 3482023) (lf 5903624711100845686792) (lf 57729796874309)))) (node (node (node (lf 1597573) (lf 1679437) (lf 12214951980) (lf 7305793433487435923464)) (node (lf 7674638256168252833928) (lf 136904298930389) (lf 1144034162321113178) (lf 6494001601647080685604)) (node (lf 11074289796) (lf 7315742797) (lf 2031660) (lf 11074289796)) (node (lf 12819292335) (lf 3162371) (lf 136355146186824) (lf 12819292335))) (node (node (lf 10000375941) (lf 14966972615) (lf 16644137018) (lf 7305577262904345001996)) (node (lf 116558232961156) (lf 120410617757850) (lf 1490972) (lf 8191291207615796346916)) (node (lf 7046750217) (lf 1144046262788374734) (lf 136353670414420) (lf 7046750217)) (node (lf 14161600707) (lf 3490125) (lf 136353669742676) (lf 14161600707))) (node (node (lf 83572078723204) (lf 1080978823360118928) (lf 136355146457194) (lf 6125012668180596998164)) (node (lf 972865490711134356) (lf 123710025179297) (lf 139646433263644) (lf 8560262136579375169606)) (node (lf 11068532859376786292772) (lf 1007715) (lf 14227767354) (lf 11068532859376786292772)) (node (lf 13356253318) (lf 3514795) (lf 1117021365481586784) (lf 13356253318))) (node (node (lf 1433739) (lf 1531272257522401300) (lf 128655075508330) (lf 8191093041535610290198)) (node (lf 15100813465) (lf 7047258185) (lf 6711476268) (lf 15100813465)) (node (lf 483379) (lf 136905775456473) (lf 14227767368) (lf 483379)) (node (lf 48933703852041) (lf 3375485) (lf 8191029983444245594120) (lf 48933703852041)))) (node (node (node (lf 1204363) (lf 114362968260804) (lf 116560447496276) (lf 7969885227341442498568)) (node (lf 10403094675) (lf 136354476007636) (lf 128653061865572) (lf 7453250307880231714852)) (node (lf 95668720124038) (lf 7584194605) (lf 116560447045690) (lf 95668720124038)) (node (lf 139650796011694) (lf 3440925) (lf 1117009269511323724) (lf 139650796011694))) (node (node (lf 13221798021) (lf 53331750395977) (lf 16644137032) (lf 7231817308207136849932)) (node (lf 819738705199775878) (lf 8523604059) (lf 123151745351708) (lf 8781650068370359042084)) (node (lf 303113) (lf 13577312605488510992464) (lf 136354475720800) (lf 303113)) (node (lf 1613893) (lf 3473749) (lf 1117021364676280404) (lf 1613893))) (node (node (lf 1155211) (lf 696403) (lf 10201366556) (lf 7674539170375017906196)) (node (lf 1269787) (lf 123709555343520) (lf 12214632492) (lf 1269787)) (node (lf 11879702695) (lf 13651140118577370775602) (lf 16643817530) (lf 11879702695)) (node (lf 57729259987013) (lf 3457381) (lf 136355146186852) (lf 57729259987013))) (node (node (lf 927837190414745734) (lf 118761551708356) (lf 10201366586) (lf 7231844337501482516506)) (node (lf 11208532131) (lf 1966313) (lf 1053954470104891436) (lf 11208532131)) (node (lf 303125) (lf 1040507) (lf 14630469704) (lf 303125)) (node (lf 58829979623499) (lf 3473789) (lf 6493992579054663139336) (lf 58829979623499)))) (node (node (node (lf 1597587) (lf 7449747535) (lf 12214919268) (lf 8560226073697495678984)) (node (lf 14161207443) (lf 12765696389844703002698) (lf 4832198684) (lf 8560081973902582349860)) (node (lf 319525) (lf 1957999) (lf 123157516910664) (lf 319525)) (node (lf 1450145) (lf 3424565) (lf 1053954470105088076) (lf 1450145))) (node (node (lf 1122439) (lf 123709085573325) (lf 15033524320) (lf 6051252709085342334988)) (node (lf 119307280507029) (lf 140202699612367) (lf 16643588124) (lf 8560289140584953397286)) (node (lf 860209) (lf 132507192074417) (lf 2031798) (lf 860209)) (node (lf 55531042086981) (lf 3490135) (lf 1117015867520712794) (lf 55531042086981))) (node (node (lf 42334217805837) (lf 14295916739) (lf 10201366572) (lf 7231844334202947633172)) (node (lf 119857170497674) (lf 15772442787) (lf 139650191573036) (lf 119857170497674)) (node (lf 16040452267) (lf 1859795) (lf 139654620758074) (lf 16040452267)) (node (lf 44535120453641) (lf 3441003) (lf 5460866824533992112136) (lf 44535120453641))) (node (node (lf 11879456909) (lf 5973270551) (lf 10201366600) (lf 6493992588950267789338)) (node (lf 12013854883) (lf 109412288176133265261609034) (lf 136353669611564) (lf 12013854883)) (node (lf 855784546461073558) (lf 25502367852) (lf 819272) (lf 855784546461073558)) (node (lf 120410282221763) (lf 3408255) (lf 8191093033839028895752) (lf 120410282221763))))) (node (node (node (node (lf 1138821) (lf 8634004080183119200394) (lf 16644243595) (lf 8560036922513145774088)) (node (lf 11879587985) (lf 5973385289) (lf 136353670168660) (lf 8191246166121964421146)) (node (lf 6778363941) (lf 130857655943338) (lf 128649974808620) (lf 6778363941)) (node (lf 11585104751532957909034) (lf 140204243271870) (lf 15704342600) (lf 11585104751532957909034))) (node (node (lf 10000343173) (lf 13893198023) (lf 16644489355) (lf 6124985642184786214924)) (node (lf 83572884127876) (lf 122060489244874) (lf 139646432804892) (lf 7674737337554715590692)) (node (lf 7046832167) (lf 140203907735727) (lf 116560447176788) (lf 7046832167)) (node (lf 14161584323) (lf 3547567) (lf 119860995244116) (lf 14161584323))) (node (node (lf 684626317392527492) (lf 132505178579089) (lf 2031755) (lf 7674566187574735667212)) (node (lf 119307280490633) (lf 53332689952801) (lf 136354475016220) (lf 7969930297422576746566)) (node (lf 95668988559498) (lf 132507124760752) (lf 123151745351738) (lf 95668988559498)) (node (lf 116561924366468) (lf 3539291) (lf 1053965465221365856) (lf 116561924366468))) (node (node (lf 1187975) (lf 1744981) (lf 123157517369440) (lf 8191048005539336503318)) (node (lf 1279038238836817932) (lf 1908841) (lf 139646432919596) (lf 1279038238836817932)) (node (lf 16174686383) (lf 17114800375) (lf 136353132675144) (lf 16174686383)) (node (lf 44535120437257) (lf 3424627) (lf 6051198663690790535176) (lf 44535120437257)))) (node (node (node (lf 1204359) (lf 44535388921925) (lf 16644137004) (lf 7674728314962298044424)) (node (lf 1812111379) (lf 123709622493337) (lf 123155503677536) (lf 7674593222366639472676)) (node (lf 1351842) (lf 7315742765) (lf 136355146186796) (lf 1351842)) (node (lf 17114325175) (lf 3482023) (lf 136355548889160) (lf 17114325175))) (node (node (lf 13221601413) (lf 16040714439) (lf 112159514787912) (lf 6051225687487578062860)) (node (lf 116558434312324) (lf 1826911) (lf 16644489244) (lf 8560226089090658467876)) (node (lf 401445) (lf 1144046262788374702) (lf 1144030865799495764) (lf 401445)) (node (lf 15235342531) (lf 3375445) (lf 1144030862041186388) (lf 15235342531))) (node (node (lf 83572548509830) (lf 1080987069898670224) (lf 136355549110384) (lf 6272586620770541846548)) (node (lf 972861642219094152) (lf 123709958062288) (lf 136355146186780) (lf 8560262142076933308496)) (node (lf 11068532857727317475340) (lf 1007699) (lf 136353669611578) (lf 11068532857727317475340)) (node (lf 13826056326) (lf 3375461) (lf 1117024664016519264) (lf 13826056326))) (node (node (lf 1695883) (lf 119311307530437) (lf 131953610391664) (lf 6051252716781923729434)) (node (lf 15100813457) (lf 7584161865) (lf 16643588140) (lf 15100813457)) (node (lf 12282388643) (lf 16712122600) (lf 1080980466318344264) (lf 12282388643)) (node (lf 57729796874249) (lf 3391869) (lf 5903651732698609958920) (lf 57729796874249)))) (node (node (node (lf 1335435) (lf 114362968260748) (lf 119858982346842) (lf 8191246156226359771144)) (node (lf 14161191059) (lf 123159866671256) (lf 16644243556) (lf 8191120070829955956772)) (node (lf 100066766635142) (lf 7315693645) (lf 123157516910650) (lf 100066766635142)) (node (lf 1564849) (lf 3457325) (lf 1008918473428697164) (lf 1564849))) (node (node (lf 73735) (lf 62127843418185) (lf 14228185172) (lf 7305604284502109274124)) (node (lf 100065759912070) (lf 123710025195727) (lf 6711476252) (lf 8191147093527231856678)) (node (lf 860197) (lf 13577312605488510992432) (lf 1491044) (lf 860197)) (node (lf 46734412161093) (lf 3490133) (lf 1117024663211212884) (lf 46734412161093))) (node (node (lf 1269899) (lf 6107603027) (lf 1245212) (lf 6051252713483388846100)) (node (lf 50031738724379) (lf 1859683) (lf 1490988) (lf 50031738724379)) (node (lf 16040468655) (lf 2023651) (lf 139646433263674) (lf 16040468655)) (node (lf 40136939708425) (lf 3506533) (lf 136355548889188) (lf 40136939708425))) (node (node (lf 2214731785) (lf 118761551708308) (lf 1245242) (lf 7305631313796454940698)) (node (lf 12013838499) (lf 2031849) (lf 1008922871206674476) (lf 12013838499)) (node (lf 169328146415636) (lf 1007723) (lf 123152013983816) (lf 169328146415636)) (node (lf 113813212455107) (lf 3506557) (lf 7231862342004387381256) (lf 113813212455107)))) (node (node (node (lf 1597603) (lf 14027448523) (lf 12214952036) (lf 8191327221019652587528)) (node (lf 12013756563) (lf 12765696389844703002650) (lf 123151745122332) (lf 7305793448880598712356)) (node (lf 2617548809) (lf 140203907735787) (lf 1491016) (lf 2617548809)) (node (lf 12752126112) (lf 3506485) (lf 136353132871756) (lf 12752126112))) (node (node (lf 1237127) (lf 132505178595533) (lf 136354475368544) (lf 6125039685380314759180)) (node (lf 119307817394327) (lf 123160269373646) (lf 112156897542172) (lf 8560289146082511536176)) (node (lf 7046832137) (lf 132507191877809) (lf 17047142526) (lf 7046832137)) (node (lf 97926090784102505085681668) (lf 3359067) (lf 136354072395866) (lf 97926090784102505085681668))) (node (node (lf 79174300680324) (lf 14295916691) (lf 1245228) (lf 7305631310497920057364)) (node (lf 18143888236565) (lf 128658095751330) (lf 4832313388) (lf 18143888236565)) (node (lf 12819226791) (lf 1859763) (lf 954875276826345544) (lf 12819226791)) (node (lf 57730333745223) (lf 3285391) (lf 5682227753418909384712) (lf 57730333745223))) (node (node (lf 14026940557) (lf 6375923735) (lf 1245256) (lf 8191093043734633545754)) (node (lf 15235080355) (lf 109412288176133265261609002) (lf 1144030862041055276) (lf 15235080355)) (node (lf 1107989974220161190) (lf 14093884496544902529118) (lf 128649974808648) (lf 1107989974220161190)) (node (lf 129206375243971) (lf 3506559) (lf 8560027915313891016712) (lf 129206375243971))))) (node (node (node (node (lf 1204357) (lf 8634058124478226456714) (lf 12214951964) (lf 8191147077034557440008)) (node (lf 14027071633) (lf 6510288969) (lf 1008926173499752538) (lf 8191327230915257237530)) (node (lf 827429) (lf 129207784521898) (lf 16643817516) (lf 827429)) (node (lf 11585104749883086422042) (lf 140204243140798) (lf 16107044936) (lf 11585104749883086422042))) (node (node (lf 11074084997) (lf 14966972619) (lf 139650191679614) (lf 6272559594774731063308)) (node (lf 954846693886673028) (lf 122060489244826) (lf 123157516910620) (lf 8191246171619522560036)) (node (lf 319497) (lf 140203773485263) (lf 14228570196) (lf 319497)) (node (lf 15235326147) (lf 3178821) (lf 123159530176596) (lf 15235326147))) (node (node (lf 684626317392527492) (lf 132506252353681) (lf 17046757502) (lf 5903651739295679725588)) (node (lf 119307817394313) (lf 1585320401457315920) (lf 819228) (lf 8560226107782356140102)) (node (lf 128654538793098) (lf 132506722107568) (lf 6711476282) (lf 128654538793098)) (node (lf 113263053914246) (lf 3408225) (lf 1144037459110953056) (lf 113263053914246))) (node (node (lf 1433745) (lf 1531272257522516036) (lf 12215058532) (lf 7231862349700968775702)) (node (lf 2080595991) (lf 62129454227529) (lf 112155286896684) (lf 2080595991)) (node (lf 16174686353) (lf 16712130743) (lf 1008922871206674504) (lf 16174686353)) (node (lf 57729259970569) (lf 3449251) (lf 6493920521460625080328) (lf 57729259970569)))) (node (node (node (lf 1335431) (lf 12249124497688531386436) (lf 12214919240) (lf 8560172030501967134728)) (node (lf 1812127763) (lf 136903762026649) (lf 1144037460855996512) (lf 8191102056431446442020)) (node (lf 11074289796) (lf 7584194661) (lf 136355548889132) (lf 11074289796)) (node (lf 17114325167) (lf 3260687) (lf 954875277900152908) (lf 17114325167))) (node (node (lf 11074183301) (lf 16040845519) (lf 1105992) (lf 6125012663782550487052)) (node (lf 1252017190627065862) (lf 6510338139) (lf 4832313372) (lf 8560262117887677497380)) (node (lf 3288637449) (lf 1080995317913600174) (lf 14631223386) (lf 3288637449)) (node (lf 14161633475) (lf 3391829) (lf 128657088397396) (lf 14161633475))) (node (node (lf 221195) (lf 1080987069898653840) (lf 12215058460) (lf 7231817312605183361044)) (node (lf 972865490711134344) (lf 123709958062240) (lf 136355548889116) (lf 8560289168072744091736)) (node (lf 7449468971) (lf 811091) (lf 119853479051322) (lf 7449468971)) (node (lf 113263053914246) (lf 3391845) (lf 1144050659827368032) (lf 113263053914246))) (node (node (lf 1695879) (lf 119311307530389) (lf 16644489368) (lf 6125039693076896153626)) (node (lf 123156108083344) (lf 16644964585) (lf 954875276826345516) (lf 123156108083344)) (node (lf 12282388627) (lf 16712122584) (lf 136353669611592) (lf 12282388627)) (node (lf 57730333745161) (lf 3416479) (lf 6051225685288554807304) (lf 57730333745161)))) (node (node (node (lf 1597579) (lf 112713499443340) (lf 119858982379610) (lf 8560181037701221892104)) (node (lf 10403111059) (lf 136354006204568) (lf 139648178307172) (lf 8560054952304818077732)) (node (lf 100067236438150) (lf 7315693613) (lf 12214632506) (lf 100067236438150)) (node (lf 1564833) (lf 3522861) (lf 1117015866581188684) (lf 1564833))) (node (node (lf 188423) (lf 62128917192781) (lf 136354072715354) (lf 7674539165976971395084)) (node (lf 100065692762246) (lf 140202833862875) (lf 589852) (lf 8560081975002093977638)) (node (lf 7046733833) (lf 13577312604388730732592) (lf 16644489316) (lf 7046733833)) (node (lf 55530505183301) (lf 3539285) (lf 1008926170010091610) (lf 55530505183301))) (node (node (lf 1400971) (lf 745555) (lf 12215058476) (lf 6125039689778361270292)) (node (lf 10403070090) (lf 7181475939) (lf 131953610063916) (lf 10403070090)) (node (lf 11745452199) (lf 2023635) (lf 136355146186810) (lf 11745452199)) (node (lf 48933703852103) (lf 3539301) (lf 1117024664687607914) (lf 48933703852103))) (node (node (lf 9731940489) (lf 117112082825364) (lf 112160387203144) (lf 7674566195271317061658)) (node (lf 15235063971) (lf 16644964585) (lf 116554944118828) (lf 15235063971)) (node (lf 105015642841255) (lf 1007707) (lf 15033172040) (lf 105015642841255)) (node (lf 120410416455883) (lf 3359103) (lf 7305649318299359805448) (lf 120410416455883)))) (node (node (node (lf 7158066364012550996100) (lf 14027448519) (lf 1491079) (lf 8560262102494514708488)) (node (lf 14161240211) (lf 12765696388194831515674) (lf 6711246876) (lf 7674728330355460833316)) (node (lf 7046750245) (lf 132507192090831) (lf 131953610063944) (lf 7046750245)) (node (lf 4765294659) (lf 3522869) (lf 1144026463994675276) (lf 4765294659))) (node (node (lf 1368199) (lf 132506252353743) (lf 1106020) (lf 6272613637970259607564)) (node (lf 119307280507017) (lf 139653010940122) (lf 116554944118812) (lf 7674737355146901635140)) (node (lf 860169) (lf 132506789224625) (lf 136355146809450) (lf 860169)) (node (lf 116561924366530) (lf 3391835) (lf 1144034160576069722) (lf 116561924366530))) (node (node (lf 112159649513604) (lf 14698569923) (lf 12215058490) (lf 7674566191972782178324)) (node (lf 18143888236557) (lf 13134568226422340206660) (lf 123151745237036) (lf 18143888236557)) (node (lf 16040452263) (lf 1728691) (lf 112156897542216) (lf 16040452263)) (node (lf 48933166964745) (lf 3408241) (lf 5903588682303826657288) (lf 48933166964745))) (node (node (lf 10805715081) (lf 12618104422856315781190) (lf 131951596798024) (lf 8560027925209495666714)) (node (lf 12013887651) (lf 131407411962059) (lf 136354072313900) (lf 12013887651)) (node (lf 1107989974220161174) (lf 14093884496544902529086) (lf 131948912345160) (lf 1107989974220161174)) (node (lf 129207314784459) (lf 12215058571) (lf 6494001586253917896712) (lf 129207314784459))))))
set_option maxRecDepth 524288 in
private def p11471 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3742ee406f86ca0db201fc183007d019618b8298807f019401f8041007610d430e86c903b60f942074065807e10d403281eb085d0196020803d0076019201fc183008200f401d8435007e019630e85eb04f6185201fc183086a0dc40378065007e049c09c86b907da1ad221ac06f06de0d9416041838806060c037828f05820044001800f085e10d421f81c30372043c08386a0883f0d9c1b64119823218220c1c3650306107c1c3418383060fa420fc18d083d199620986fa83070d9401f803d0702060c20f40a780de01940534659807e00f40c6817a805300a4025463986d20e120d8c1b106c110a601881c0848703b4121442784520bfc0d881ca88431bcc10a424384860b4220ec03d0162004c039441985ae0b7a20bc369031a0e1a209c30f05120b9c0dc8708882307fc10b440b805a017a203c28f06dd005e00b842887f319c432c4299820a0b8a053c3390499005e20580170832029c20b867108260de420e837b076a0a0c12982690146101a053c40701aa1064205841d06f21c6a00bc42508160fe40368059002e015420380a705320354208828b06de0d940e7842705860acc332868704f61a12208c407081610441b2836f05220ffa208c42701aa0a64036805300aa0b0c159863900b6196420840a7880e01b402c8013000a015c02a84170ce218c415482ab06ae0d6c1b782910e1a029c18384208cb301640298017000a196238ec3b504cd080e06a82028e370fac1de82028e330af41c44717838209da32cc1c3042d18fe32a80df0c45189e02c805304820852210c62702861082318c05900aa0adc154462780ae18c431380df01c21962313c63100a6015c31380dd0c7d1c5612a82688ce3016402a86708d2707cc3494713873e0eda338c259055519361f8838d066518c6029805700aa18c433880e30c990e461c8837e8e03016402b83f4883b0c5c20e463781c6037431b43cf8e02099a1a5c31d0689055e1e783a506960b8207cc15701f11c460a9870e86930d241a7827e81ff03fc08083608e1f03cc089470d85960b02116c08500e506a611681a8877f0efc14e43db812e02da056c253050609a2054c0ad000e02a21e5c35706dd07161e583da837f06fc00581c4866f0fc41c68336829b04240a6470b84b209d2384c3af079e0b7c1a782668e0f096413b470583fe0aaa381c2690e030ed41bd46ff83fe0a9237ec3af05621bee1e382c68df30c9403940e58146039204ec09d01ad1bde0b58186853f095414f407980a601e403946f5800e042a379c2070412068c10c4665813e1992378c09701ad1bbe04086e980520722049c09301ad027e06b80d9013e0a9216dc2db0dd106b60d681ab06c11bb619183828dc308b40e743f9802602da193c32707050fd618e830487e7055419d816887df00f403943ed867e093218fc31f00e5024604880b6834b06940e1422b845606a21f3c22b039d06160b581848167024405941a7877a0a6a0d2c1a7034a0d821f1c37b07920b1a1d5c3ab06f50d6603e805c82f705ec1ac818287a3009402241dd85ca0772060c1eb01810bf61ba82fc85f70dd417d429b86ee0a6a1bec37306f906161bc8184853f0ddc14f429d86ee0a720c3c379030d0dfe1b9837e86a70f9c1a943cb87ce0f421d2c3ef07d90e8e1d283a2873f0e941cf4397874a0e5a1e4c3cb07910f0e1e583c287770f2c1dd43b587960ed21d5c3cb07550ea61f183a887a70f8c1e943d987f20f621bdc3f506f50fb61f6837a87d70fac1bd43f187e60dea102c3f106f5080e1bb86e0837b015c0de41cd80b2080a02fc05300bd072e02c8204822b00fc08a4113807e044a08bc03f022d051602b8144828f015c0a340f980ae03e20a4c057029102d601e80b4816f00f405b404d80760132059c03d0165035e02a80d6838f01040e541a98082073203bc1a9038d008e011807700891bae0b086d28dd30b6400f439587c60e52373c07900bb014c02e421f863a0e22013c027043d1b4602b86d0840f0164103420980b20822372c221058502c601e80b08dc705541a046e184ae0abc14e40498076009402446dd81d60b4a1dfc3fb07de0efa1d7c3ef075d1b4e111807287ef0094025408f80ee023a1d0c3f907410e461bd86d307ed023e029802300b9011e012804680c3023c030438f804e0722057c21d00e50186030838f072202ba022c03b0089036602a80d88223015c08843e180b21b72088c159028d043608680090221064e0338192871b0e341f046df80521b5230cc2310425036e02a80da81f703ec07e836087cb0d9c1b7435387ca0d4a309c24506890ec61f383b087d30d941c243bd87f20ef21d3c2dd06c10e6e1f3839a8717059c0b2807285bb006400d82dc837b05640a24001837a00041d383e90715093e0ff821284930924034824e87bb0a140f4c25304cd012e01d804a83bb077430c81d90c250776060861b03ba18420ebc06901dd03060f481d70c2d011e01d807f0182011a1c8c3dd0721089617180f786f60f441f383f081eb03d407b8360838f010411281c68dbb089c10441cf8082073a36dc09504c51b6603f803b018e011a36bc36506dd087e01d8049810201220e4c03b0091068610f80410342072236ac03b01060122369c3f907d51b460ad814681f303e40a243cf87de0f3a2cbc29106dd08d611a82390b2d) (ReplayFast.packedGroup 6 0x4b4311838f00ce1c3c0908624824b00c4055411f823e1a4409f85f0823f04cc09a8604806f00dc08f812b024a00dc08f812b0be5047e01b8131026e047c2ff4125824a17c2328c1eb0159139e18a84e68c1f076c0e8860e8c930204039463f85220afa168c19b05a118f6075819c83cf0af420b41e185ca07840f3463b8c7e1922224c63b0cda038432a443b80da19c414582bc827b1124158843a825704ac09e81370d15134e070863c85330a642694445802e0b9420f844480b3016402b830682e3007400d81708bd3006c12f80d70555177614086d6891f03e42ee83028917041c0818500890f028c25d40f7861203da116c4870916123a0c3c16b0286061a097c10507d9048e0c0873b0161047612c843904e9046618d864c807308bc1164037806e04642fe4037806e048c08e869a806f1a4409786b6806b00d401b80390bd107b60c68639033a03a419141a784aa0b5c0dd81ed03e6069a325c241042518be07180dd0c5d0cbe1ab872e86570cac197822f070d19063a283868c670b3404382ce8c5718ac07080dd0c8118ae31980e30ce5134e269862a888f111c31244d38cba037c32844478c96037c32b4443820e040c26942ed85da163417585d485db0bb42c4443981260aaa217c0ff028906f607f81bc88370c4c18784ea882b035c0e0c0070036070213ec6df05a5057e05b80ca8203020c0264097812e02c2057c2b7054d029e0af811680830ad436282a4807f089c0e6401180aa021c057400f828e051408083008007000c221400d863a0c0a001c447001a00fc15686d7051e01bc28280a7082a10bc020803d00760044001800f0386043c20d810704f909fe11c830f04fd108e14786d6882b1964223400d888e196421c8423007e1b5c15682af082a0a5412c800c8def0c0c0a086f68d8707543614447888e110a006c00d054d111e21c803f0562111a3a8c0a304d51d3e1ae835503010bee18482fa85fb0c2417e4419861210623a6c3670b2d1d2e1238744853b095c06a829c8e930e2c1a2474786ca165a37cc0ed0e890c8e19186f8845b05541164745831e01ca279c28d09e51d0e15b82d08e47096412e80da8b770acc15885ba87570ac41f1414b8286052a1a6c2330e46083c1a683aa8e830884160415182a2051a39fc15102891bd600c86f4835f06bc0e6409b813602da39ec31b06051c7e0ae811286631c7c155416182c20cc2103c687040d1cee0c0873981360d8239bc3070642051239ac3450e67019c03483308e63057c089472f86be05f2243c2b10566121a245c2af09151bce1b3816f02f914560b58514890b097c0e543f387e60fa2240c481090907d610a86f303ea0f8237ec255077d1206142848087970f2c13a42fb85ae0bea1dfc6fd07d50df61b182b304ae0efc1be472580d20b0a15cc2b907111afe15687248ccb0c5c184850c834f069c1e644138c6a13c415e42898512104a17ec2d705f903de1ba80f6882708e4332427f882609fa278c3e9045e18d2131c01d04c50c2e18584f085c71afc17143d583760f52396c06905811cae18d82ad0a091c66038815b0e3118660f886188e53058c19a46fd877a0a721eec2890dfa0f72393c237046615b2392c31b07051c8e14481b50466099c10783a907650cde11c8163066d1c860b1814a8e3f089c160470b8e3e0a0c385471f8b520a142bc470b850e15ba334c0b102f5199e11382290a0910a603482bc8777085c03e824c821701c415e4061806e018207ac0f502150e6e1bb83ba86a30424112427d86a209f40f281d10bed09f6334827d0d490d4634e827d0ccd03de07b841883470e6c1a8817480670964139870b034610a2017c259006600bc13b471d862e0e921eac4190e3a0f52371c2e500dd0eee12a83ce876b042412d42e185c21b8c1a341dd87920eec1da836304a60ac40ee471b84820b42386c2410599166e12083408a0b0d941c144f381d60b3a0d8c1af03610c2e184830a89e313c418b831509e513c628283190b350c2e186830b09e11bee1ab82a68d9b08741684687843a1a1a365c0a30e051b260dd81e885c308a4198425b86ea0b5c184821181ee0b82104c211043a09cc12d825904111b1610e82cc8d83002c08746bf876a0f5235cc087049909fe1ef833283bb099c13f81d1058d03060ee80c08d0f08a41a240918122033a342c0a3015916d60dc83dc899f133c05185b48ceb03ac14b464383860862266c0a3099918d61b2838683bf08c40ef41d383c2074a30fc0c70bc11876117815b00e5185611b82c68c1b063431c4609831218e20a9c153022d03ce0798114816b0d7c0c04091816a024406845ed805e02aa1d7c3af04d1077e0ed81e683bb077c0ee40c183be186c060861e83d715a405184b483bf077c0f545eb837616822f1c259054d178603f804c8bbf0b640fe8300865b040c083849e86570cac038832c8bbb0d541ad80fb087f054c0894435805a0172207c081009907b618a82de83cf07b40f281e70d8d07b635f81ed0d8107be1ad8302801b003406b41d383b2074a052c00d000602ac14680a483bf077c0ed81e10d9907ae0f781eb03da1b2a0f7c6c503de1b1a0e9c1d30c190fb616b830905c1046608c860485330a6433a80e10c850a6607180dd0c6909ee0ff83008307060c2f185db01be17820c1c1830bbe03842f6418381c6)) (q (ReplayFast.packedGroup 6 0xe841cf814d09d9034e0068041002201e43858087014a15f40f582530e060c342754087863a07fc314827b001e0d540ac8320802315ac00880e50616034c185870b014a094c0f587028023000c020800d056e18c40438247047e1d14320838906ae0c9419e80af054a00440ce40e580820034380814b034e160407280d2834f000c38082b7043e1d2c04340d3814a08141d880d28297000c03880690401039618b84e681a715843488576808315ac2c3800d0b1201040698365014a106c36b806f05020b940728577040a0ec40d3814b015a028c1da84b8834f1b4c0d381b303d1069e0ff83bb049d052e342849a81cb162400680410836034c0528575040a0ec432840d38c62027a020c589014a0104069856d0ad215742b3830f0e4e039415686d705020f8a072c0d30ada01042b3855d0e4e15a418780e50b11034e0208589014a052c15681a70dae01bc14082e501a6158c18782530d9612c20d3c0a50afe157c2ba823706220a0c1f1414b82961624020836506de0a0403782e50ac2034e2c380d30aed052e2c480410afe157c2ba8311046e15fc072c5050636029403782e50c9901062c48365001a165c23c836500820a042cb857b08ee0c440dd82b70d920ecc1d4870f00060d9415b83870c6207c4333820f0df208c2043c2b70e8619d41664041856e021c12583570081027e0018365056e090c3208667013e1862069c1bb061e1c241e383df0c2a1cac1994079856e1c3433a871a801b003406980e50a3a000c32c841f031a1834278832506720cec0ce80790841046619d81ed052903962b7800d01a60394385828104820b4c075848081cb15cc072858109da100c084811881cb02942a3854309ba12bc18b82550d95002e00583e081a715ac2c480d308fe069c28f40d38b120034072814b034e034c2b941a786ca165c0c6841281a7106c1b28597098e0954069414b8ae600342c480e50dae0a0422c8451087e028c08cc2e70d6d039620d8365014a150c12a847106de165c1408545055e0fac1bd839b077a0f240d9829a81a702941df82af0a3500fe08c83ec801b15842b5858901a600342bd857301ca1612006c365063a0c84282803f001904660a583d6807f056400781af037900361fa803f0019039637181bb03e6069c39581c481a715842b5857301a606ec18883930b11034e18880e50b12034c2b8857f0dae0a0405283eb0dfa0e6c1de82ad053e1414371820d023103962b080e5044d098e00c8262844f1584205856a835f0d5c0d78227064d102e17682ef0a9206fc2bd81bb0d0615cc06a84b681cb15cc072856b062206ec1c9c5dd0735039627585690a8e0d940f584b500b60354072836f0bd20e4a188c311062a15fa015c05f081600ac13b44498ade17ac2c0443f821211ea16dc00305b5021e00182b70c62021c1cb4403890e15ba1cbc2b7070508061008710807f0b6401f42cf83fe1bfc154826101ad02961bc8548807b0adc167402d805a093a01dc43f0161000e201800301d600f401d8397014a032220cc133024e1a3a1cbc03d007603ac06742fb824217ca150c5d105d616220ecc1d90c361b0c36341df86020c1c0ad842e83b3077c0ec8616818f01fc06386e904f1071620c81c505f5038e2e281430aa10386071863a81bb037407080df0cbd037609580dd0c89038e22480e301ba18b20a5c397029501863a880a302e9013e0278060844f0a8411381ae80a3014402786808bdb0d84130825f003d131e36b828f098212dc03782e5098e06e42da83b307a601942504095812a17b2043c387059e021c1664599848e0d122adc37306f2156a124c2c90491015e02b861c8b2315842c881b90b31171e15985c68c330ad41544039870a00e41c343478112093210ac241068e085403d8213842a10d410945d38cca141c18685d2846308c43a1460f86d20adc1c345e987620a0438a42e78e261c5213fc2e704fd170e00d800b01550e9e04e83a701ad008e011802902020862213c241068d0f5621382a484d709ac38986b682eb1c4c0ba43d18b76170a043c0870dd5077614281dc83b3076430741fb83f617a20a5c30d0295088e0448222817303141e840b3817202ca0b7c16f0e750c2618483d4858f063c38c41a180ee068410a40b586ae02d20aec15d022d0a6e163861905350e961d28239078e193435f82c68ddb0aec376433386220cca1dfc0d5077d1c860cd83448c670adc28243ef86261c82125c63304960b32016c1c3005a0852111c22307dd1c4603982bb0e1f027c15446d385760c9a362c6f50bd91ade0b581748d3705fc0c0815d0c491a4614186c88bbf0b6c183411f823e177a339c287055e0f8a336c25903fe10e413b4659863a18320d6c1ad038d195e2dd85ce823f04a408f45df823e049c08d85fc829300740a2814902b6177a32ac36505e918a60ff83f4866708dc1994321863a0e1218fc321063d16e615885b8830f0d5c1af817e829b05ac1848109030e050c0a680e102e9188e0ff83068bb70d741aa817c8257176c09586548bb718a409585db0266049c311462581f6044a311c6250e22188a302c0890c09195609c85da8c930554039822f082d18160aa86d287df0cf41264085810a0fba21fc0990e7104de01d8648826302f4058412b826204ac314413181020e3c0e486230012046c21f86248257) (ReplayFast.packedGroup 6 0x7434485fb0d2a1aac359866b022601d40a7821b0032013c06d867c809b0d9c01d404b86ce03bc0eb8199010a00d60bd817e805700041f2832105ba0a540ce818d005604341b3822f007608fc18e822d020e00a2015c04d02021cd2014c699027217ea011c66102721792010c12d0266179a000c2dd083e0d9c00081650676123c091842f0565007620c85fa80030b7432c841f06420f9414a8367033a062c00780690002048c04b81bd003a00ac16d833901160fdc0148276803b00040868023020e0a7a000c2dd0cb2107c0388321033a062c0078069045e0f9414a8265021a0d9c07c825502ee05e407d80090032007407880fd03da1c8c137826d03de012c08c8339006a08b40e6810700a21aac10585fb0cc61a9c350867d0042067c0ed808d00010c861f280ef032e0c8207dc0fb04a90c861b38131022608ea098c01902da04c217dc321053f0a7c17d85f0864304b408d81330bfd0916196811b04890b76179841e85670654181848f0bb50956089871f056506ee27f855b0946144412a84e2816306ec112409d8e0a1bc404e817e807700ec16e80b085b30c7419e809301ae001c16c4097812e0c72007c01f01ca1a1c007423b8de619a204bc35b0e9e025c17341f980d207e411d8212856b0a2c1f24131826205fa091c36706b60d7c0914289856a1b3430c427b81461ada10bc3730755068603b81a1042d08ce11983dc849f1a7434f81db03b106ee2c881bb0641073e0e785cd05121632001c6ff04f6188c396800281ef093c07b41b7836e0714285433d84b20b9a127c305038906de2c481b70b4108261b98108823b0a3408e8208828b07fc1278411028a00241ac4333831a183a04fc09f03cd042608481a283cf07a40f3433183720182102c2bf03c61ac2087c015000a043a0d1c20503460842193c01d0d8104760ff811c864b0c5c26a4323862e136a104c28d041e082408e402d83fe00b20fbc2410c4e06bc1a2821303ee0102171c37305c50c860db856a863f0954244429b8536127a073c0090db1031e0b58174809f039c0274047808e031a100c5e301260802071c48b0a0216542db85c501c61a4a0d8c6fb070505c60b881b0847f0d6c11f431d84b20c4c0f6417b82f605b4089422f85821d04117834486330a34279820f023a1b92185c6df06150b1e378869a828f0b1c0a340ed81da039218ac19707110c4e04e82e681ff03fc0de873f03390c46392871a819b02dc066430b8dde1cd4374414d829a0fb2184c3b906910b5e16b82e9020a0842183c0d50cfd09ae11c826a84fb09f406f84ca846b08d422442d986b60b6438b430586f20dd42ab40f78a1a03dc28342e18da204441c242db86060c1416c81cc836b017403d82e0829306d40dc84bc80230b6c0a4801086030c5c26b42fd80660472170c7330b310b7e16f850f061e141a14dc319097901c603b8071003a0b820fec5b3053615320a4c14903f90b8616c82fc83c7078c170423786020c5418b84ee846b08d411b85aa860313dc18c858e828b0c1c0a28300846f06d40dc859c846b06dc0dc8592839f08d411b4071839e1b8403b8071001d0bf639b830083fb07f418342e786620a9a171c3790aa9078e0f182af0b810b860f185c885bf0c4c18b85d485a7195c15783d0859b08e415c416982d20d1a15cc2b90266049c34642b98bf2046c30041d583aa1a920b4c07100d205a206fc29903060754315812b0572037c32742b98cb6075432e42378b1a159411b8578856703bc0ce42a98c42049c35d415b8236180a0a2c15b028900c601881c281df019c077429f827204cc093868a83b317dc2fc81d10be9074e0e981d88537050c27d42898466168a13fc1b905c616d213cc3f107a606e416f834f079d09d613f86bf0511097605081b30e0d0346146827904ba031c068425d851a09d4066825d016d0866120821884fb00342c1426b86ee19ca134c1b5069902be1af809d015d095612b82b3077d089e158822684970abc2a74245888e18bc269866e83c70acc2dc41e186aa09120e9c1e103a6182c0f18610848b0d6c15b83d5072d08fe1ae869a83230644192863881a309f4068423d82f603e4398830284630864122823d003d08562cd824105c20852113c5c70b6d003e0078304843f032c06780250da9083e14686dc841b0324374827684031c1c20a85e283e701041a1405b8996142402d859e83db09641b041e9882e08bc306417584a6028c0ba8268838b0c5c1a841af82ce184a04fc3690dda010404f41a7810e0672006c00d0b12108c23e4159831a1834069819c829b0f341ec82fc8073066401c4087831a005c043405782ce010403982b88007000c02b414b800617b201cc0030071046600185de81cb000c18f40d380061812056c0030c91027e00181ec810f000c3a2407980061d22039c00306450106001838a803f000c03940118006007a006c56b00820044006809f00f21474001841f07ca18341fc811880f3094c03c800d0082004404f857b0aee0a0c28e8003083e0f9430682e5052a0cec0f6842d061210c203cc00d008200442bd8549010e1b5c14084b700f2158204fc6310c660c741b286ed013e02b406b8261074d02b615b80af090a0aa203cc1bb0146041c13540118ad600340208011010e01e42a480d30af2162c25d80a3015a0ecc1d683b7072a))) (q (q (ReplayFast.packedGroup 6 0x19dc06e86370ca5000e001810d0002002c19980d90026141c17a82a10b7a154c2648103060d004e02882dc8017000c08680010016004c283849505ea0a84081803300e9004e001874d00021242005c0130002174400182b5083e090400e802100461c6c06b80290e4a07d4109800b036900a60fb8289067605840ce402387ca1d341b3824105960b440cb8345047604c43984021856a0f9401681f900420b0c38d4021848203b4390401d800e006c0e182190c9606d4373805d03fe0c42009c00105e6107c2e84011845601dc0e381ab0549000e00180010ba1003e12c802f01e9000e0868002801300a4099812d0c0d000e20f82dd000618340c6809f06760c840ce400386ce0b741f2841f0002000c203800f033606540b38165067e00d405d86f1017e0044025817d035a044c004805d034a09f41188013097e12f425a81490466130a009c0df01c2040c275401187ca00d405f86f101760d9c20380010c7e004415c801d044e132c2df80130b8e092c16280d50c8d007600e841902b500460278112801f003c00082dd06ce000c20383e5045e00440c58197007608fc01580d700420b9c387825f0d0e058400f81af03950086088804d00a6023c062830b0462081c071824501c212fc25e84cb096a0524119401180020d9c20383e5033a030c05e861f030e0e9c15380210026089c0b98028801f0b7420f8367001e066c0ca8044801f000416e83670006101c17183e5050208bc01181890316065c007803b047e00ac06b801100960b9c167818104a203e438f830300120c6c055805f00aa130c24580e080ab01540f5801306c60dfc1c883fd03ba08da02ac12b00b60d8c1bf839107f60ebc11b401186ce000401d823f0056013404780c50086014c05a818103be05b40f88011048a038414d84bf097a12d413484c280a71c7c027c2630c49013617d80c90c4a170c36d403b82f202fc17d402387ca0d9c0ce80bd026208fc11e4003800600ea010c021004500ee1b383e500020a5401d823f063a116c249830d05c6125c229831f08e5011619d804480070d9c1f28295009a096400182d8809b000424b848d08a611cc034848880970d7c1894045891e0acc19780fe8027132c05185ac800b048435e40018002011402a80050026014c0878107080a10ac02580eb0812038405080ab0d6e19c42798399086e0ab41de829c80970004022842b020e043c222804b081a013432c80590895013621e844500ca013a025c433087a11140368063089a0be412682390d590116025804d008a000400681e90c1a0634075810d020e18f40ac805702aa04dc056820f05da0be42fe807b0d5a01d40ed81a10d51012e022804d0002012c1508107021a00cc038404b80020bb40228001009a012c019c28d041e13cc110831905860474019407185ea01d4038821480eb08d40df86a280e3109c0fc804080d703941a0404d80020a84026406982d60d8c1b980d504ae0df4101831b07820f141a983a305aa1bda02cc12f02860f340a683a1063618240c2404d809a0114000809f00d2173c281837300b20c5c26285a90146042202cc0590b9d01a604f806b009f156c083804f062e128c27184fb02d601a2027c1070e16013a035c09f00cb041c08680590a220c5c17a806480b3156c083810d00b2096403585d301ee09740d1406b8ab6000c0db40598b760afc17a86b08007000c382835d06aa0b1a026c001020e013416f806b0c1a0c6c0ab83df00b21ca42ac84cf00e10166271805900e30de40d1406b8002012a034c28302e9012e08382df0ab6068c12d83f104220e5416a8059099e0fbc02584cd03f9012e1f8838d072a0fbc0b1804a80b313ec05184a2809b0164000810705be0434026806906d20b8418282f9001a1a5c03585cb066e175a035c2d702861562034c10705be043417c806480b3000402c40658bb204240e280a103661c1c15f82d30d610166178804d020e043402c8369031a105c0f38259013a073c17e82490d5901662ec81c5036e06cc3368204809b041c16f84e306f2068c11280a103661c1c0f381ba808b000424c4015862e0822000c001021e01143a6806d00d6018c0028015083e072416e811305f60cec3068107058204f400e4045800201141b3836f05160194200404587ca0a54000810f00c60014022806d00d600541b3841d05ba044c11f823b05f601640cc804c805b07ec16782c900590006000806900cb1d341b3836f06da0b94140825308fa06e413383b307a6019422e406986ce00043a6836f0516120a028c3670e9a06440c68659007600d2025c1410e7a0cd2000c001083e012c000810707ca0d9c2038281083e0b940288069062e127427a80c709bd01a603484b30a8a031c2b3406984fe169a028c3e506ce101c1408051062e01c403484a509ca031c27e4071893613a406384dc80d30c5c03481dd073a128413d84e080d30c5c20384f880a30d9c203841f05ca01a41b98051014901a61f28367080e0a0420f82e5009d014613f85b0809f096c0588211044a0dec16a834f03660f0c02782790e06028c25b404f8982152c2d78203028a1692025c09f05e500ae1b38019022605ba000c3e505ba0004015804b009a0a5201ac3670069013620f833b067e05940a8810d020e103c3068367009a08fc02781ed032a05ea027c2bf045a) (ReplayFast.packedGroup 5 0x4d409f813b0d1e180c01386b4801f0004297400585521aec01380048007000403786d707d2029c001833b033a043430f82fa8007003c278863500061d1c15e400f87d2000405384f1000611d423183ff08da119c0838457021a113c06c802b02c6035423586790cf60ca409381370bdd001e0a184d88007003c17980070006008c074800f00e60fa417a400f800e003c001806f01d2006c14980190e16004200cc001071e1bd436280cc80230a8401086ae801f000c0038423001e011c0008011014e0092008c00708460044001800f008e19c400d8389057607cc35c801900390096086811e80330a84010810d0bfa1ab40ed86a8801f03a43388655070a01cc17b40078006006c000802d0bc200541b2863507d20a54053843b0072003c17d400380360004001802d08fa0054037836507d2067414a840f014e0cec111846508da003c16640038006006c00080250062001c0378018806300041f4801985260242003c0250002005c0ce800300360554111833b03520074048803f05260dac01880c907b602dc1558019000e02640a582ff065500c636285c30062000401e403f8002098404d80c9012a049401ec443007900960ce800300360204012829307e601ba012c19d0102072401280070002057a001c00104b2067401f800304e61bbc048400380360aec338804102d20124033800301721bbc383400388460bdc008801d04b2000402281d3041a10d41ed80030959012621182bb0ce2010400e801b02d2000408b8137008a032405b86f505ee047a022c25904e210e403b82f703a500fe12c867107120a9c0aa83db007e011404080b90419011604980c8807f00fc15383db019e0124065403f857604dc0484037810601fc1a58036807b093c0ec81e503a900de0c9819c802b0f9426a837107ca0b9401b86d70a7a005429a403781420f2c1f2852707ca028c25540358002150200dc01b01d600ba00dc03f056e105c01e8743006a14141cb81b107120d5c043818f054a035c0498243048e0224041803700360a5a01ac2b700961c3c0338743048e004412181e100fa020c02280af007a105c0068037009a02a401a81bf06c20a8c06f8454809b0adc100403785220bbc08b810d006d012e022803f034d01163a1863101a500fe15b803f0e860874387403f856e1c3c114831480770de414383a4806b0d9414b403380020c5c26c402f800211a2016c00108dd00ae0b1810505d200fa00dc01b03821c1c0e64029800214ea00fc221003d008e00080168043041c0818506803b000428e401380021482005c15d014e0fa2001c1830016076c14c400180060004220400b81ba)) (q (ReplayFast.packedGroup 4 0xd94000800f0012165c00980110a520c0413f40138b4e145419884a680230c3c13a803b0a25003e003810700de0b9436b828106ca000422f846d06f20c3c007846105160e94298400f8002117c0b581b900c2113a003c001005e002400385390a5a148c08382eb064609fa003c0010a3a000400382eb0a69001e000853506e6003c00a82810002041c26a82b1000d003e01780150002002414885a709a2040c0008015050214540ba84a680130a3c00a4005800a0054000801300120a1c1428533002214aa004c005002a000429b810700260bac21280090a56003c008c0eb041e034404880b3043d003e00280150026003c0008533055e004436786af021610a4193838f07ce007c0604011800a005417a4009800a00540008537020e004c175803304fd00160028029051e0b94000851d0002149c00085350002041c192827e800f0c5c10b81c50e3a08440e88308800b00140108013000214dc01982eb003200140048001002614dc17580010a661094010810d001e0abc35882bf021610a400f806b0a32051c29f80070d2d00260078011000b0a44037863f03c60004002815d01e604540a9819d01ce0022008c01d05da00d40008537061e041c008853300330a3413f852a8023000429b830f04d5001600881290236001435840118d76) (ReplayFast.packedGroup 2 0x52001c36b82810002000c23380090a2e14940b584a9088605d2001c0070002003423480010016000c00b836500120014376810d010e065417d808f010600dc021807907021c3c0b88643039500360038107001a01bc17286d70502))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11471 : (runProg 5 (evenMask 217) (s11471,get4 s11471 0) p11471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h43 h46 h51 h64 h79 h94 h96 h100 h107 h114 h115
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u28 (R u26 (R u20 Z1396 20) 26) 28)
  have u12 := (R u28 (R u26 (R u20 Z1408 20) 26) 28)
  have u60 := (R u28 (R u26 (R u20 Z1409 20) 26) 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s11471 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1911,(R Z4012 u12 12),Z6813⟩,⟨(R u71 Z366 71),Z2242,(R (R (R Z4847 u12 12) u60 60) u100 100),Z7340⟩,⟨(R u65 Z856 65),(R (R Z2766 u118 118) u125 125),(R (R Z5292 u86 86) u114 114),(R u65 Z856 65)⟩,⟨(R Z1391 u92 92),Z3257,(R (R (R Z5696 u60 60) u100 100) u114 114),(R Z1391 u92 92)⟩⟩,⟨⟨(R u1 Z37 1),(R u71 Z2012 71),(R Z4356 u27 27),Z6881⟩,⟨Z440,Z2332,(R (R (R (R Z4932 u51 51) u78 78) u86 86) u115 115),Z7543⟩,⟨(R u28 (R u20 Z975 20) 28),Z2855,(R (R (R Z5452 u27 27) u60 60) u100 100),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u65 Z1689 65),Z3589,(R (R (R Z5745 u51 51) u60 60) u115 115),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2070,(R (R (R Z4676 u51 51) u114 114) u115 115),Z6938⟩,⟨Z583,(R (R Z2452 u79 79) u107 107),(R (R (R Z5016 u51 51) u78 78) u115 115),Z7801⟩,⟨Z1023,(R (R Z2925 u118 118) u128 128),(R (R Z5506 u27 27) u60 60),Z1023⟩,⟨(R (R Z1761 u100 100) u114 114),Z3737,(R (R Z5831 u51 51) u115 115),(R (R Z1761 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z317 7),(R u121 Z2128 121),(R (R Z4803 u12 12) u27 27),Z7084⟩,⟨Z657,(R Z2582 u58 58),(R (R (R (R Z5230 u51 51) u86 86) u93 93) u115 115),Z657⟩,⟨(R u71 Z1175 71),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5658 u51 51) u100 100) u115 115),(R u71 Z1175 71)⟩,⟨Z1828,Z3829,Z6732,Z1828⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1923,(R (R Z4116 u60 60) u78 78),Z6837⟩,⟨(R u71 Z370 71),Z2253,(R (R Z4877 u12 12) u114 114),Z7408⟩,⟨(R u26 Z882 26),(R u62 Z2777 62),(R (R Z5302 u86 86) u114 114),(R u26 Z882 26)⟩,⟨Z1553,(R (R Z3261 u125 125) u128 128),(R (R (R (R Z5700 u51 51) u60 60) u100 100) u115 115),Z1553⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z2019 71),(R (R (R Z4404 u51 51) u93 93) u115 115),Z6890⟩,⟨(R (R Z489 u78 78) u90 90),(R (R Z2345 u110 110) u125 125),(R (R (R Z4960 u27 27) u78 78) u114 114),Z7550⟩,⟨(R u28 (R u20 Z979 20) 28),Z2866,(R Z5470 u27 27),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u65 Z1698 65),Z3675,(R Z5772 u60 60),(R u65 Z1698 65)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z2077 u100 100),(R (R Z4708 u51 51) u115 115),Z7054⟩,⟨(R Z593 u92 92),Z2485,(R (R (R Z5045 u60 60) u78 78) u114 114),Z7827⟩,⟨(R (R Z1074 u86 86) u93 93),(R u57 Z2939 57),(R (R (R (R Z5527 u51 51) u93 93) u100 100) u115 115),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z1814 u100 100) u115 115),Z3762,(R (R Z5846 u51 51) u115 115),(R (R Z1814 u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z2159 u46 46) u58 58),(R (R (R (R Z4808 u12 12) u27 27) u51 51) u115 115),Z7210⟩,⟨(R u96 Z801 96),(R u20 Z2679 20),(R (R Z5248 u86 86) u100 100),(R u96 Z801 96)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u121 Z3057 121),(R (R Z5666 u100 100) u114 114),(R (R Z1231 u84 84) u86 86)⟩,⟨Z1835,Z3866,Z6757,Z1835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1951,(R Z4328 u27 27),Z6864⟩,⟨(R u65 Z415 65),Z2287,(R (R (R (R Z4889 u12 12) u51 51) u114 114) u115 115),Z7499⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R u62 Z2786 62),(R (R Z5312 u60 60) u86 86),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1597,Z3427,(R (R Z5712 u51 51) u115 115),Z1597⟩⟩,⟨⟨(R u65 Z70 65),Z2030,(R Z4500 u100 100),Z6920⟩,⟨(R (R Z541 u79 79) u107 107),(R u43 Z2407 43),(R (R Z4991 u78 78) u100 100),Z7564⟩,⟨(R u20 Z983 20),(R Z2877 u115 115),(R (R (R Z5489 u27 27) u51 51) u115 115),(R u20 Z983 20)⟩,⟨(R u65 Z1704 65),Z3710,(R (R Z5782 u51 51) u115 115),(R u65 Z1704 65)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2083,(R (R (R Z4739 u12 12) u78 78) u100 100),Z7061⟩,⟨(R Z598 u92 92),(R (R Z2504 u110 110) u128 128),(R (R Z5215 u27 27) u86 86),(R Z598 u92 92)⟩,⟨(R u71 Z1158 71),(R u57 Z2946 57),(R (R Z5566 u93 93) u114 114),(R u71 Z1158 71)⟩,⟨Z1819,Z3778,(R (R (R (R Z5855 u51 51) u60 60) u114 114) u115 115),Z1819⟩⟩,⟨⟨(R u71 Z332 71),Z2177,(R (R (R Z4814 u12 12) u93 93) u100 100),Z7295⟩,⟨Z811,(R (R (R Z2714 u84 84) u114 114) u115 115),(R (R Z5262 u86 86) u114 114),Z811⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z5681 u100 100) u114 114),(R (R Z1282 u90 90) u93 93)⟩,⟨Z1871,Z3876,Z6793,Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1976 u110 110) u118 118),(R Z4344 u27 27),Z6874⟩,⟨(R u65 Z427 65),Z2295,(R (R (R (R Z4896 u12 12) u51 51) u60 60) u115 115),Z7519⟩,⟨(R u20 Z971 20),(R u62 Z2792 62),(R (R (R Z5429 u27 27) u60 60) u93 93),(R u20 Z971 20)⟩,⟨(R u96 Z1640 96),Z3563,(R (R (R Z5738 u51 51) u114 114) u115 115),(R u96 Z1640 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2047,(R (R Z4654 u51 51) u115 115),Z6929⟩,⟨Z574,Z2435,(R (R Z4998 u78 78) u100 100),Z7624⟩,⟨(R u28 (R u20 Z987 20) 28),Z2910,(R (R Z5498 u27 27) u114 114),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1726,Z3718,(R (R Z5818 u51 51) u115 115),Z1726⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 Z2115 121),(R (R (R Z4772 u12 12) u86 86) u100 100),Z7070⟩,⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R u121 Z2550 121),(R (R (R Z5220 u27 27) u60 60) u86 86),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u71 Z1169 71),(R u121 Z2957 121),(R (R Z5584 u60 60) u93 93),(R u71 Z1169 71)⟩,⟨Z1824,Z3801,Z6395,Z1824⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z2188 u110 110) u122 122),(R (R Z4839 u12 12) u100 100),Z7307⟩,⟨(R u65 Z849 65),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z5272 u51 51) u86 86) u115 115),(R u65 Z849 65)⟩,⟨Z1384,(R u62 (R u57 Z3131 57) 62),(R (R Z5691 u60 60) u100 100),Z1384⟩,⟨Z1900,Z3881,Z6801,Z1900⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1919,(R (R (R Z4030 u12 12) u51 51) u115 115),Z6815⟩,⟨(R u71 Z367 71),(R u43 Z2243 43),(R (R (R Z4863 u12 12) u51 51) u115 115),Z7375⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R Z2767 u118 118) u125 125),(R (R Z5296 u60 60) u86 86),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1392 u92 92),(R (R Z3258 u125 125) u128 128),(R (R Z5697 u100 100) u114 114),(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z62 65),(R u71 Z2013 71),(R (R Z4362 u27 27) u60 60),Z6887⟩,⟨(R u26 Z459 26),Z2339,(R (R (R Z4935 u60 60) u78 78) u86 86),Z7544⟩,⟨(R u20 Z976 20),Z2859,(R (R Z5453 u27 27) u100 100),(R u20 Z976 20)⟩,⟨(R u65 Z1692 65),Z3596,(R Z5750 u60 60),(R u65 Z1692 65)⟩⟩,⟨⟨Z178,Z2071,(R (R (R Z4702 u51 51) u60 60) u115 115),Z6939⟩,⟨Z585,(R (R Z2453 u79 79) u107 107),(R (R Z5036 u78 78) u114 114),Z7810⟩,⟨Z1032,(R (R Z2926 u118 118) u128 128),(R (R Z5524 u93 93) u100 100),Z1032⟩,⟨(R (R Z1762 u100 100) u114 114),Z3739,(R Z5837 u60 60),(R (R Z1762 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z318 71),(R Z2131 u107 107),(R (R Z4805 u12 12) u27 27),Z7092⟩,⟨Z663,(R Z2586 u58 58),(R (R (R Z5233 u60 60) u86 86) u93 93),Z663⟩,⟨(R u20 Z1195 20),(R u57 (R u43 Z3030 43) 57),(R Z5660 u100 100),(R u20 Z1195 20)⟩,⟨Z1830,Z3830,Z6733,Z1830⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1924,(R (R Z4196 u27 27) u86 86),Z6856⟩,⟨Z386,Z2280,(R Z4882 u12 12),Z7490⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R u62 Z2780 62),(R (R (R (R Z5305 u51 51) u60 60) u86 86) u115 115),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u96 Z1584 96),Z3317,(R (R Z5703 u60 60) u100 100),(R u96 Z1584 96)⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z2021 71),(R (R Z4416 u60 60) u93 93),Z6894⟩,⟨(R (R Z491 u78 78) u90 90),(R (R Z2346 u110 110) u125 125),(R (R (R (R Z4961 u27 27) u51 51) u78 78) u115 115),Z7558⟩,⟨(R u20 Z980 20),(R Z2872 u115 115),(R (R Z5471 u27 27) u60 60),(R u20 Z980 20)⟩,⟨(R u65 Z1700 65),Z3677,(R (R Z5777 u60 60) u114 114),(R u65 Z1700 65)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z2079 u100 100),(R Z4716 u60 60),Z7055⟩,⟨(R Z595 u92 92),Z2487,(R (R Z5046 u78 78) u114 114),Z7828⟩,⟨(R Z1098 u30 30),(R u57 Z2942 57),(R (R (R Z5546 u51 51) u93 93) u115 115),(R Z1098 u30 30)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z3763,(R Z5848 u60 60),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z2162 u46 46) u58 58),(R (R Z4809 u12 12) u27 27),Z7212⟩,⟨(R u96 Z803 96),(R u20 Z2682 20),(R (R (R Z5252 u86 86) u100 100) u114 114),(R u96 Z803 96)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z3105,(R (R (R Z5667 u51 51) u100 100) u115 115),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1836,Z3873,Z6761,Z1836⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1971 u110 110) u118 118),(R Z4332 u27 27),Z6865⟩,⟨(R u65 Z418 65),(R (R Z2289 u100 100) u107 107),(R (R Z4890 u12 12) u114 114),Z7506⟩,⟨(R (R Z966 u84 84) u115 115),(R u62 Z2787 62),(R (R Z5421 u27 27) u93 93),(R (R Z966 u84 84) u115 115)⟩,⟨(R (R Z1605 u79 79) u93 93),Z3454,(R Z5715 u60 60),(R (R Z1605 u79 79) u93 93)⟩⟩,⟨⟨(R u65 Z71 65),Z2041,(R (R Z4508 u60 60) u100 100),Z6924⟩,⟨(R Z543 u107 107),(R u43 Z2413 43),(R (R Z4995 u78 78) u100 100),Z7565⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z2899 u64 64),(R (R Z5492 u27 27) u60 60),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1712,Z3712,(R Z5784 u60 60),Z1712⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u57 (R u43 Z2086 43) 57),(R (R (R Z4745 u12 12) u78 78) u114 114),Z7063⟩,⟨Z599,(R (R Z2506 u110 110) u128 128),(R (R (R Z5216 u27 27) u86 86) u114 114),Z599⟩,⟨(R u71 Z1161 71),(R (R u57 Z2948 57) u58 58),(R (R (R Z5575 u60 60) u93 93) u114 114),(R u71 Z1161 71)⟩,⟨Z1821,Z3780,(R (R Z5858 u60 60) u114 114),Z1821⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z2183 u110 110) u122 122),(R (R (R Z4820 u12 12) u93 93) u114 114),Z7299⟩,⟨(R u65 Z840 65),(R (R (R (R Z2715 u84 84) u100 100) u114 114) u115 115),(R Z5264 u86 86),(R u65 Z840 65)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R u62 (R u57 Z3125 57) 62),(R (R (R Z5682 u51 51) u100 100) u115 115),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z1879,Z3877,Z6795,Z1879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1987 7),(R (R Z4346 u27 27) u114 114),Z6876⟩,⟨(R u65 Z428 65),(R Z2316 u46 46),(R (R (R Z4925 u78 78) u86 86) u100 100),Z7520⟩,⟨(R u28 (R u20 Z972 20) 28),Z2825,(R (R Z5447 u27 27) u100 100),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z3566,(R Z5739 u114 114),(R u96 (R u94 Z1646 94) 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2058,(R (R Z4656 u51 51) u115 115),Z6932⟩,⟨Z576,Z2441,(R (R (R Z5000 u60 60) u78 78) u100 100),Z7630⟩,⟨(R u28 (R u20 Z988 20) 28),Z2911,(R (R (R (R Z5501 u27 27) u51 51) u60 60) u115 115),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1729,Z3722,(R Z5821 u60 60),Z1729⟩⟩,⟨⟨Z267,(R u121 Z2117 121),(R (R (R Z4778 u12 12) u86 86) u114 114),Z7074⟩,⟨(R (R Z651 u79 79) u93 93),(R u121 Z2551 121),(R (R Z5221 u27 27) u86 86),(R (R Z651 u79 79) u93 93)⟩,⟨(R u71 Z1171 71),(R u121 Z2961 121),(R (R Z5586 u60 60) u93 93),(R u71 Z1171 71)⟩,⟨Z1825,Z3805,Z6713,Z1825⟩⟩,⟨⟨(R u71 Z363 71),(R u43 Z2198 43),(R (R (R Z4843 u12 12) u100 100) u114 114),Z7309⟩,⟨(R u65 Z851 65),Z2740,(R (R Z5275 u60 60) u86 86),(R u65 Z851 65)⟩,⟨(R Z1388 u92 92),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R (R (R Z5693 u51 51) u100 100) u114 114) u115 115),(R Z1388 u92 92)⟩,⟨Z1902,Z3882,Z6803,Z1902⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1920,(R (R Z4044 u12 12) u60 60),Z6816⟩,⟨(R u71 Z368 71),(R u43 Z2244 43),(R (R Z4866 u12 12) u60 60),Z7380⟩,⟨(R u20 Z877 20),(R (R Z2769 u118 118) u125 125),(R (R Z5299 u86 86) u114 114),(R u20 Z877 20)⟩,⟨(R Z1469 u30 30),(R (R Z3259 u125 125) u128 128),(R (R (R Z5698 u51 51) u100 100) u115 115),(R Z1469 u30 30)⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z2016 71),(R (R Z4364 u27 27) u60 60),Z6888⟩,⟨(R (R Z487 u78 78) u90 90),(R (R Z2342 u110 110) u125 125),(R (R Z4936 u78 78) u86 86),Z7547⟩,⟨(R u20 Z977 20),Z2860,(R (R Z5467 u27 27) u114 114),(R u20 Z977 20)⟩,⟨(R u65 Z1694 65),Z3620,(R (R Z5763 u51 51) u115 115),(R u65 Z1694 65)⟩⟩,⟨⟨(R Z188 u84 84),Z2072,(R (R (R Z4704 u51 51) u60 60) u115 115),Z6941⟩,⟨Z587,Z2463,(R (R Z5040 u60 60) u78 78),Z7823⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z2928 u118 118) u128 128),(R (R Z5525 u93 93) u100 100),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z1764 u100 100) u114 114),Z3741,(R Z5839 u114 114),(R (R Z1764 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z319 71),Z2136,(R (R Z4806 u12 12) u27 27),Z7185⟩,⟨(R (R Z677 u30 30) u46 46),Z2666,(R (R Z5234 u86 86) u93 93),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1217 96),(R u121 Z3045 121),(R (R Z5661 u60 60) u100 100),(R u96 Z1217 96)⟩,⟨Z1831,Z3837,Z6734,Z1831⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1925,(R (R Z4248 u60 60) u86 86),Z6858⟩,⟨(R u1 Z392 1),Z2281,(R (R Z4883 u12 12) u114 114),Z7496⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R u62 Z2781 62),(R (R Z5308 u60 60) u86 86),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u96 Z1586 96),Z3335,(R (R Z5705 u60 60) u100 100),(R u96 Z1586 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z2022 71),(R Z4472 u100 100),Z6918⟩,⟨(R (R Z492 u78 78) u90 90),Z2401,(R (R (R Z4964 u27 27) u60 60) u78 78),Z7559⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z2873 u115 115),(R Z5472 u27 27),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u65 Z1701 65),Z3707,(R Z5778 u114 114),(R u65 Z1701 65)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z2081 u100 100),(R Z4724 u60 60),Z7056⟩,⟨(R Z596 u92 92),(R (R Z2501 u110 110) u128 128),(R (R Z5052 u60 60) u78 78),Z7844⟩,⟨(R Z1101 u30 30),(R u57 Z2943 57),(R (R Z5549 u60 60) u93 93),(R Z1101 u30 30)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z3775,(R Z5850 u60 60),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩⟩,⟨⟨(R u71 Z326 71),Z2164,(R (R Z4810 u12 12) u27 27),Z7293⟩,⟨(R u96 Z804 96),(R u20 Z2685 20),(R (R (R Z5256 u60 60) u86 86) u100 100),(R u96 Z804 96)⟩,⟨(R u121 Z1276 121),(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z5669 u100 100),(R u121 Z1276 121)⟩,⟨Z1837,Z3874,Z6764,Z1837⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1974 u110 110) u118 118),(R Z4338 u27 27),Z6866⟩,⟨(R u65 Z422 65),(R (R Z2290 u100 100) u107 107),(R (R (R Z4892 u12 12) u60 60) u114 114),Z7509⟩,⟨(R (R Z967 u84 84) u115 115),(R u62 Z2789 62),(R (R Z5424 u27 27) u93 93),(R (R Z967 u84 84) u115 115)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z3531,(R Z5732 u114 114),(R u96 (R u94 Z1634 94) 96)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z2042,(R (R Z4570 u51 51) u115 115),Z6925⟩,⟨(R (R Z544 u79 79) u107 107),Z2429,(R (R (R Z4996 u78 78) u100 100) u114 114),Z7585⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z2900 u64 64),(R (R (R (R Z5494 u27 27) u51 51) u114 114) u115 115),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1723,Z3713,(R Z5786 u60 60),Z1723⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u57 Z2089 57),(R (R (R (R Z4746 u12 12) u51 51) u78 78) u115 115),Z7068⟩,⟨Z609,Z2507,(R (R (R (R Z5217 u27 27) u51 51) u86 86) u115 115),Z609⟩,⟨(R u71 Z1165 71),(R u121 Z2955 121),(R (R Z5576 u93 93) u114 114),(R u71 Z1165 71)⟩,⟨Z1822,Z3782,(R (R Z5860 u60 60) u114 114),Z1822⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2185 u110 110) u122 122),(R (R (R (R Z4821 u12 12) u51 51) u93 93) u115 115),Z7300⟩,⟨(R u65 Z845 65),(R (R (R (R Z2716 u84 84) u100 100) u114 114) u115 115),(R Z5270 u86 86),(R u65 Z845 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R u62 (R u57 Z3129 57) 62),(R (R Z5687 u100 100) u114 114),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z1898,Z3878,Z6798,Z1898⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z2007 71),(R (R Z4348 u27 27) u114 114),Z6878⟩,⟨(R u65 Z430 65),(R Z2318 u46 46),(R (R Z4930 u78 78) u86 86),Z7539⟩,⟨(R u20 Z973 20),Z2853,(R (R (R (R Z5449 u27 27) u51 51) u100 100) u115 115),(R u20 Z973 20)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z3569,(R (R Z5741 u60 60) u114 114),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2059,(R Z4668 u60 60),Z6933⟩,⟨Z579,(R (R Z2449 u79 79) u107 107),(R (R Z5006 u78 78) u114 114),Z7730⟩,⟨(R u20 Z989 20),Z2914,(R (R (R Z5502 u27 27) u51 51) u115 115),(R u20 Z989 20)⟩,⟨Z1734,Z3733,(R (R Z5826 u60 60) u114 114),Z1734⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R u121 Z2119 121),(R (R (R (R Z4779 u12 12) u51 51) u86 86) u115 115),Z7075⟩,⟨Z653,(R (R Z2556 u114 114) u115 115),(R (R (R Z5223 u86 86) u93 93) u100 100),Z653⟩,⟨(R u71 Z1172 71),(R u121 Z2962 121),(R Z5653 u100 100),(R u71 Z1172 71)⟩,⟨Z1826,Z3823,Z6715,Z1826⟩⟩,⟨⟨(R u71 Z364 71),(R u43 Z2207 43),(R (R (R (R Z4844 u12 12) u51 51) u100 100) u115 115),Z7317⟩,⟨(R u65 Z853 65),Z2741,(R Z5276 u86 86),(R u65 Z853 65)⟩,⟨(R Z1389 u92 92),(R Z3232 u64 64),(R (R Z5694 u100 100) u114 114),(R Z1389 u92 92)⟩,⟨Z1903,Z3885,Z6804,Z1903⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1921,(R (R Z4064 u27 27) u78 78),Z6836⟩,⟨(R u71 Z369 71),(R u43 Z2247 43),(R Z4876 u12 12),Z7392⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z2770 u118 118) u125 125),(R (R (R Z5301 u60 60) u86 86) u114 114),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1472 u30 30),(R (R Z3260 u125 125) u128 128),(R (R (R Z5699 u51 51) u100 100) u115 115),(R Z1472 u30 30)⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z2018 71),(R Z4368 u27 27),Z6889⟩,⟨(R Z488 u78 78),(R (R Z2344 u110 110) u125 125),(R (R Z4959 u27 27) u78 78),Z7549⟩,⟨(R u28 (R u20 Z978 20) 28),Z2865,(R (R (R Z5468 u27 27) u51 51) u115 115),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u65 Z1695 65),Z3632,(R (R Z5769 u51 51) u115 115),(R u65 Z1695 65)⟩⟩,⟨⟨(R Z189 u100 100),Z2076,(R (R Z4706 u51 51) u115 115),Z7053⟩,⟨Z590,(R (R Z2475 u46 46) u64 64),(R (R (R (R Z5042 u51 51) u78 78) u114 114) u115 115),Z7825⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z2930 u118 118) u128 128),(R (R (R Z5526 u93 93) u100 100) u114 114),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z1813 u100 100) u107 107),Z3759,(R Z5842 u114 114),(R (R Z1813 u100 100) u107 107)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2157 u46 46) u58 58),(R (R (R Z4807 u12 12) u27 27) u114 114),Z7207⟩,⟨(R u7 Z716 7),Z2678,(R (R Z5247 u86 86) u100 100),(R u7 Z716 7)⟩,⟨(R u96 Z1228 96),(R u121 Z3048 121),(R Z5665 u100 100),(R u96 Z1228 96)⟩,⟨Z1834,Z3861,Z6737,Z1834⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1945 u46 46),(R (R Z4322 u27 27) u100 100),Z6861⟩,⟨(R u1 Z398 1),Z2284,(R Z4888 u12 12),Z7498⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u62 Z2783 62),(R (R Z5310 u60 60) u86 86),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u96 Z1588 96),Z3386,(R Z5711 u114 114),(R u96 Z1588 96)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z2023 71),(R (R (R Z4494 u51 51) u100 100) u115 115),Z6919⟩,⟨(R (R Z514 u12 12) u27 27),(R u43 Z2402 43),(R (R (R Z4967 u78 78) u93 93) u100 100),Z7562⟩,⟨(R u20 Z982 20),(R Z2874 u115 115),(R (R (R Z5483 u27 27) u51 51) u115 115),(R u20 Z982 20)⟩,⟨(R u65 Z1703 65),Z3708,(R (R Z5779 u51 51) u115 115),(R u65 Z1703 65)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z2082 u100 100),(R (R (R Z4736 u12 12) u27 27) u78 78),Z7060⟩,⟨(R Z597 u92 92),(R (R Z2503 u110 110) u128 128),(R (R Z5054 u60 60) u78 78),Z7849⟩,⟨(R u7 Z1145 7),(R u57 Z2945 57),(R (R Z5560 u93 93) u114 114),(R u7 Z1145 7)⟩,⟨(R (R Z1817 u107 107) u115 115),Z3776,(R Z5852 u60 60),(R (R Z1817 u107 107) u115 115)⟩⟩,⟨⟨(R u71 Z329 71),Z2166,(R (R (R Z4811 u12 12) u27 27) u60 60),Z7294⟩,⟨(R (R Z806 u78 78) u79 79),(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z5258 u86 86),(R (R Z806 u78 78) u79 79)⟩,⟨(R u121 Z1277 121),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5670 u60 60) u100 100),(R u121 Z1277 121)⟩,⟨Z1838,Z3875,Z6765,Z1838⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1975 u110 110) u118 118),(R Z4340 u27 27),Z6867⟩,⟨(R u65 Z424 65),(R (R Z2292 u100 100) u107 107),(R (R Z4893 u12 12) u114 114),Z7510⟩,⟨(R (R Z968 u84 84) u115 115),(R u62 Z2790 62),(R (R (R Z5425 u27 27) u93 93) u114 114),(R (R Z968 u84 84) u115 115)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z3534,(R Z5736 u60 60),(R u96 (R u94 Z1635 94) 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2044,(R Z4644 u60 60),Z6927⟩,⟨(R (R Z545 u79 79) u107 107),Z2430,(R (R (R (R Z4997 u51 51) u78 78) u100 100) u115 115),Z7586⟩,⟨(R u20 Z986 20),(R Z2904 u64 64),(R (R (R Z5497 u27 27) u60 60) u114 114),(R u20 Z986 20)⟩,⟨Z1724,Z3715,(R Z5817 u114 114),Z1724⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u57 (R u43 Z2095 43) 57),(R (R (R Z4769 u12 12) u27 27) u86 86),Z7069⟩,⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R u57 Z2512 57),(R (R Z5219 u27 27) u86 86),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u71 Z1167 71),(R u121 Z2956 121),(R (R Z5582 u60 60) u93 93),(R u71 Z1167 71)⟩,⟨Z1823,Z3783,(R Z5869 u60 60),Z1823⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z2187 u110 110) u122 122),(R (R Z4838 u12 12) u100 100),Z7302⟩,⟨(R u65 Z847 65),(R (R (R Z2717 u84 84) u100 100) u115 115),(R (R Z5271 u86 86) u114 114),(R u65 Z847 65)⟩,⟨Z1378,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5688 u51 51) u100 100) u115 115),Z1378⟩,⟨Z1899,Z3880,Z6799,Z1899⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u71 Z2010 71),(R (R (R Z4350 u27 27) u51 51) u115 115),Z6879⟩,⟨(R u65 Z431 65),(R Z2320 u46 46),(R (R (R Z4931 u78 78) u86 86) u114 114),Z7541⟩,⟨(R u20 Z974 20),Z2854,(R (R Z5451 u27 27) u100 100),(R u20 Z974 20)⟩,⟨(R u1 Z1663 1),Z3570,(R Z5742 u114 114),(R u1 Z1663 1)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2064,(R (R (R Z4674 u51 51) u114 114) u115 115),Z6934⟩,⟨Z581,(R (R Z2450 u79 79) u107 107),(R (R Z5015 u78 78) u114 114),Z7798⟩,⟨(R u28 (R u20 Z990 20) 28),Z2923,(R (R Z5504 u27 27) u60 60),(R u28 (R u20 Z990 20) 28)⟩,⟨(R (R Z1759 u100 100) u114 114),Z3735,(R Z5827 u114 114),(R (R Z1759 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R u121 Z2126 121),(R (R (R Z4799 u12 12) u27 27) u93 93),Z7077⟩,⟨Z654,(R Z2581 u58 58),(R (R Z5228 u86 86) u93 93),Z654⟩,⟨(R u71 Z1174 71),(R u121 Z2963 121),(R (R Z5657 u100 100) u114 114),(R u71 Z1174 71)⟩,⟨Z1827,Z3827,Z6716,Z1827⟩⟩,⟨⟨(R u71 Z365 71),(R u43 Z2210 43),(R (R Z4846 u12 12) u100 100),Z7318⟩,⟨(R u65 Z854 65),Z2757,(R (R Z5290 u60 60) u86 86),(R u65 Z854 65)⟩,⟨(R Z1390 u92 92),(R Z3233 u64 64),(R (R Z5695 u100 100) u114 114),(R Z1390 u92 92)⟩,⟨Z1905,(R (R Z3992 u12 12) u27 27),Z6807,Z1905⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11471 ok11471)
