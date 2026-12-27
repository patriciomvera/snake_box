import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s32034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 12282290339) (lf 126450682888216) (lf 12282290339) (lf 12282290339)) (node (lf 6644359235) (lf 1008922872280514644) (lf 6644359235) (lf 6644359235)) (node (lf 136904835916005) (lf 828759099465662500) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1417357) (lf 94565516541959) (lf 1417357) (lf 1417357)) (node (lf 11745452199) (lf 1144008871808401452) (lf 11745452199) (lf 11745452199)) (node (lf 100949364644900102929465414) (lf 82472767504396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121147495)) (node (node (lf 954862087049461892) (lf 1144016568994218042) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503480342) (lf 1026919678603984948) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909840411) (lf 93469494558756) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 1318945) (lf 123154362925152) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 9371927876426256826426) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 6051225687487578062860) (lf 1892579) (lf 1892579)) (lf 3309887))) (node (node (node (lf 1335431) (lf 116557292929035) (lf 1335431) (lf 1335431)) (node (lf 15637881009) (lf 136347495825432) (lf 15637881009) (lf 15637881009)) (node (lf 125908377182403) (lf 9150612001129799385178) (lf 125908377182403) (lf 125908377182403)) (node (lf 827437) (lf 7305766433879904206896) (lf 827437) (lf 827437))) (node (node (lf 1695879) (lf 954862086109429812) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 9150593961442522431532) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078771728) (lf 90169885884436) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 206716307161192)) (node (node (lf 50031738707987) (lf 119855827861576) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 7822284278442500816950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 130853024677926) (lf 69825498701915) (lf 69825498701915)) (lf 3227925)) (node (node (lf 1008911880453079184) (lf 126453166243942) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117023) (lf 8412670166292385923136) (lf 140200686117023) (lf 140200686117023)) (node (lf 125909316706469) (lf 7010510422517748121612) (lf 125909316706469) (lf 125909316706469)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 116557292929048) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 7822239236948668891180) (lf 12550758563) (lf 12550758563)) (node (lf 12101532530700077023300) (lf 9150621013826612281444) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 7584211049)) (node (node (lf 14027202705) (lf 1144013269854748683) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 8412535051706494795828) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 91269531746326) (lf 14698569923) (lf 14698569923)) (lf 1720444884563640414)) (node (node (lf 12684845205) (lf 139647037456456) (lf 12684845205) (lf 12684845205)) (node (lf 1414164371814629402) (lf 8412697182392592056374) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070927) (lf 13154844740) (lf 14967070927) (lf 14967070927)) (lf 3178789)) (node (node (lf 1351717) (lf 864785690750451736) (lf 1351717) (lf 1351717)) (node (lf 175926223028272) (lf 9150611986836148224064) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 828747003763834900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539285))) (node (node (node (lf 352267) (lf 810742500255236140) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 9150422824656682041388) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13624713357) (lf 16443113520) (lf 13624713357) (lf 13624713357)) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 100064887177270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 981883680853655604) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728663) (lf 111061009776666) (lf 1728663) (lf 1728663)) (lf 17249067257)) (node (node (lf 4228112411) (lf 1026940568519524363) (lf 4228112411) (lf 4228112411)) (node (lf 12685107381) (lf 9372062982216054931510) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490641) (lf 122058944790596) (lf 141302345490641) (lf 141302345490641)) (lf 3391797)) (node (node (lf 12148056197) (lf 954863182198259736) (lf 12148056197) (lf 12148056197)) (node (lf 106115288670369) (lf 1026943867054456904) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394278) (lf 7010528444612839030810) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 15503646887) (lf 116555749425176) (lf 15503646887) (lf 15503646887)) (node (lf 15235326147) (lf 9371972926716181774420) (lf 15235326147) (lf 15235326147)) (node (lf 136355080093924) (lf 855785095410728998) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647179) (lf 1116987273641295883) (lf 647179) (lf 647179)) (node (lf 16040452263) (lf 8486457131592242069548) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 91268860657676) (lf 16040730831) (lf 16040730831)) (lf 7986798647)) (node (node (lf 10256524826167014998022) (lf 954868679756480523) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015777091735) (lf 9150620987438333214772) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 107763145932836) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178765)) (node (node (lf 35736342700049) (lf 1144037459715145824) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823216672799) (lf 9150611983537613340730) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859747) (lf 7010456379322219577356) (lf 1859747) (lf 1859747)) (lf 3408193))) (node (node (node (lf 1597579) (lf 9060614155) (lf 1597579) (lf 1597579)) (node (lf 127555698213028) (lf 810742495758942252) (lf 127555698213028) (lf 127555698213028)) (node (lf 125908377182341) (lf 9371981937213971415130) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574767) (lf 1044943977549987910) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574581133446) (lf 981883684142137396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 9150611975841031946284) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 12349243412) (lf 1728595) (lf 1728595)) (lf 16712130793)) (node (node (lf 12550660251) (lf 125353386082376) (lf 12550660251) (lf 12550660251)) (node (lf 12416639157) (lf 9371810780636921724982) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451359) (lf 108863060230186) (lf 69825364451359) (lf 69825364451359)) (lf 3277079)) (node (node (lf 3422871587) (lf 1144040758250029158) (lf 3422871587) (lf 3422871587)) (node (lf 140200551866543) (lf 8265123235300205346880) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 7674611223571009454092) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 123154362794008) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 8486322023603420708908) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 9372063007504822370404) (lf 1663051) (lf 1663051)) (lf 62129856913457)) (node (node (lf 1812127763) (lf 864791188308672523) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 7084387492795500675124) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647172) (lf 104463671476246) (lf 186922681647172) (lf 186922681647172)) (lf 141304358953183)) (node (node (lf 12684894349) (lf 1026937269984591883) (lf 12684894349) (lf 12684894349)) (node (lf 105016045559963) (lf 8412724203990356328502) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587343) (lf 14899675230) (lf 17114587343) (lf 17114587343)) (lf 3260711)) (node (node (lf 55528894341157) (lf 1008900880973791256) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421881) (lf 1116998268758130752) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805726957799) (lf 828755799856988180) (lf 135805726957799) (lf 135805726957799)) (lf 3490139))) (node (node (node (lf 1400971) (lf 94567060275244) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 8043645201829859950636) (lf 3288719403) (lf 3288719403)) (node (lf 13960298636) (lf 16443293766) (lf 13960298636) (lf 13960298636)) (lf 2023635)) (node (node (lf 29138736029701) (lf 864793387331960843) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424759972) (lf 1116991671688036404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023623) (lf 90170691190816) (lf 2023623) (lf 2023623)) (lf 17249018049)) (node (node (lf 6375858207) (lf 1035947770391609434) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 864793390553235514) (lf 12953559213) (lf 12953559213)) (node (lf 17248821409) (lf 122059079008326) (lf 17248821409) (lf 17248821409)) (lf 3522869)) (node (node (lf 125906229502117) (lf 1144014369366392856) (lf 125906229502117) (lf 125906229502117)) (node (lf 7121298999747529801888) (lf 125351842578504) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870067985174806694) (lf 7453340374375221149722) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 1035947767908483096) (lf 12416508069) (lf 12416508069)) (node (lf 15235375299) (lf 1144030862041284692) (lf 15235375299) (lf 15235375299)) (node (lf 15235375275) (lf 828759099868315690) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302673) (lf 819754091852234763) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 8265123224305089069100) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 107761535320076) (lf 16040714439) (lf 16040714439)) (lf 16712130743)) (node (node (lf 819742003734659206) (lf 1035933476472012864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 837769591081353270) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 130852890460196) (lf 120410684874907) (lf 120410684874907)) (lf 3326221)) (node (node (lf 10625756950164884619280) (lf 125353386180708) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691405495) (lf 1116994970223247418) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778806341) (lf 8781343810401557757964) (lf 6778806341) (lf 6778806341)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 94560952975371) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 8412526040109193527340) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12027736546106338197510) (lf 1026943867859796064) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503584177088541343790) (lf 8560226103384309628990) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 3288604689) (lf 1035926879402246196) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9371981911925203976236) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 111060607123476) (lf 6107586579) (lf 6107586579)) (lf 16712016057)) (node (node (lf 14698373275) (lf 126450682888203) (lf 14698373275) (lf 14698373275)) (node (lf 16711622839) (lf 1116992771199664182) (lf 16711622839) (lf 16711622839)) (node (lf 15101321435) (lf 12349472816) (lf 15101321435) (lf 15101321435)) (lf 3424537)) (node (node (lf 12013838499) (lf 136347495825419) (lf 12013838499) (lf 12013838499)) (node (lf 7084410014100092207262) (lf 9150566950839874437184) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029942616135) (lf 7010555458514021908492) (lf 61029942616135) (lf 61029942616135)) (lf 3342667))) (node (node (node (lf 319495) (lf 126452897726488) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 7084387488397454164012) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 1144050653250650224) (lf 1695947) (lf 1695947)) (lf 7583965233)) (node (node (lf 10403094675) (lf 981884780365135883) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 837768494254080052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681532436) (lf 114359276273686) (lf 186922681532436) (lf 186922681532436)) (lf 141304358756543)) (node (node (lf 103364831690892) (lf 116555749425159) (lf 103364831690892) (lf 103364831690892)) (node (lf 105015911211163) (lf 1026920778115612726) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 108864402407486) (lf 53332689952801) (lf 53332689952801)) (lf 3244331)) (node (node (lf 12148056227) (lf 1116987273641295896) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389089) (lf 1035944469373550664) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 8191246162823429537812) (lf 131407143526599) (lf 131407143526599)) (lf 3342687))) (node (node (node (lf 1206973497100812292) (lf 981879282806915083) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 16443572328) (lf 5436465223) (lf 5436465223)) (lf 1728691)) (node (node (lf 10182981044251920580612) (lf 981886979388424203) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 9371900851529957670964) (lf 1499191) (lf 1499191)) (node (lf 1108007568218308758) (lf 104464342564896) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195139)) (node (node (lf 14966595743) (lf 1117012563415990362) (lf 14966595743) (lf 14966595743)) (node (lf 1548461) (lf 102262098165818) (lf 1548461) (lf 1548461)) (node (lf 6913040483) (lf 127556905664586) (lf 6913040483) (lf 6913040483)) (lf 3473719)) (node (node (lf 1368103) (lf 1144016568389681176) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 1117019159478976584) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498697) (lf 891813892027105312) (lf 57731273498697) (lf 57731273498697)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 15637880999) (lf 125351842578456) (lf 15637880999) (lf 15637880999)) (node (lf 11953940559313576148996) (lf 1008926170815397978) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15168258218) (lf 999900283755282474) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433739) (lf 864790088797028363) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 9150566939844758159404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843434569) (lf 127552744914956) (lf 62127843434569) (lf 62127843434569)) (lf 2023655)) (node (node (lf 153933775577110) (lf 105560632983563) (lf 153933775577110) (lf 153933775577110)) (node (lf 135802505322647) (lf 837769593765707830) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 108862791794726) (lf 120410617757850) (lf 120410617757850)) (lf 3260687)) (node (node (lf 12953329809) (lf 1117018061242564708) (lf 12953329809) (lf 12953329809)) (node (lf 106115691372719) (lf 1035933474257174592) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731139018789) (lf 7010501415318493364236) (lf 57731139018789) (lf 57731139018789)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 102258473893899) (lf 2483200005) (lf 2483200005)) (node (lf 11611234467) (lf 9371756731943835041836) (lf 11611234467) (lf 11611234467)) (node (lf 44535120453701) (lf 9150621011627589025888) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718415) (lf 8560289158177139441734) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 98963563118603) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 6863008549512073887796) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 130851816718356) (lf 14295916691) (lf 14295916691)) (lf 2007229)) (node (node (lf 10805797013) (lf 7516782603) (lf 10805797013) (lf 10805797013)) (node (lf 16711688377) (lf 954863184077553718) (lf 16711688377) (lf 16711688377)) (node (lf 17114603743) (lf 114361021104176) (lf 17114603743) (lf 17114603743)) (lf 3277083)) (node (node (lf 15235080355) (lf 1144050653854679160) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588483047582) (lf 1008911877164236864) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 56631493189671) (lf 7453340366678639755276) (lf 56631493189671) (lf 56631493189671)) (lf 3391829))) (node (node (node (lf 1630343) (lf 9329049624) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 8264979109117012951084) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698537163) (lf 16442982432) (lf 14698537163) (lf 14698537163)) (lf 811059)) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856916) (lf 8412580087702768582708) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295802005) (lf 93468823470106) (lf 14295802005) (lf 14295802005)) (lf 1153061708850118878)) (node (node (lf 2214846487) (lf 1144030862645379156) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 9150620988537844842550) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193520556703776) (lf 130854635290686) (lf 193520556703776) (lf 193520556703776)) (lf 3211569)) (node (node (lf 125906229436579) (lf 1035926877187244056) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744801) (lf 1035947767908483144) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726941351) (lf 7453205266386399789082) (lf 135805726941351) (lf 135805726941351)) (lf 3490145))) (node (node (node (lf 11611021453) (lf 1026915282100977708) (lf 11611021453) (lf 11611021453)) (node (lf 11879702699) (lf 1026915279751938092) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 134705074077790) (lf 6375989323) (lf 6375989323)) (lf 2007253)) (node (node (lf 12147925125) (lf 102263641997370) (lf 12147925125) (lf 12147925125)) (node (lf 11437260579116744491030) (lf 8412724202890844700724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711950549) (lf 114359947362336) (lf 16711950549) (lf 16711950549)) (lf 3293443)) (node (node (lf 12819095703) (lf 1144034161448697946) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956091) (lf 954865383100809274) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 127558247841886) (lf 15504023779) (lf 15504023779)) (lf 3440955)) (node (node (lf 10847144907794593103878) (lf 1026926274868150296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033730115) (lf 1144050653250650184) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642341) (lf 8560226086891635212320) (lf 66528037642341) (lf 66528037642341)) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 3473785) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 7516782616) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 8486529211176512684116) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 7010555471708161441828) (lf 15638257893) (lf 15638257893))) (node (node (lf 139275) (lf 94567060602924) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 8043735273822407524396) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 84671790792716) (lf 14027448523) (lf 14027448523)) (lf 8121147447)) (node (node (lf 30238247673875) (lf 1144016568389681163) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091763) (lf 9150611980239078457396) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275530) (lf 96768029491236) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3514795)) (node (node (lf 35736342749209) (lf 123152819290123) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823216705583) (lf 8412724206189379584058) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 6125012663782550487052) (lf 15504007363) (lf 15504007363)) (lf 3326271))) (node (node (node (lf 1597575) (lf 119855827861515) (lf 1597575) (lf 1597575)) (node (lf 101166882275492) (lf 139646433361944) (lf 101166882275492) (lf 101166882275492)) (node (lf 15369674949) (lf 9371972930014716657754) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 891817192172601406) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 954862082686615563) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 9371954890327439704108) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206735) (lf 91269397528596) (lf 15101206735) (lf 15101206735)) (lf 206716307161192)) (node (node (lf 10404224882845061103626) (lf 119852807815179) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651826838) (lf 8412580088802280210486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701903) (lf 96768432144426) (lf 69825498701903) (lf 69825498701903)) (lf 3162391)) (node (node (lf 2617548835) (lf 1117019160485757030) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309487) (lf 954868681635692608) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108474179749) (lf 7453232280287582666764) (lf 128108474179749) (lf 128108474179749)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 119852807421959) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 8043600165833586163756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1477237857281687620) (lf 9371981942711529554020) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 7584211025)) (node (node (lf 1543675923) (lf 837769595309211702) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 8486322028001467220020) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 93468555034646) (lf 14698569875) (lf 14698569875)) (lf 1720444884563640382)) (node (node (lf 12684845197) (lf 981901276059746388) (lf 12684845197) (lf 12684845197)) (node (lf 1414164371814563866) (lf 8486484158687564480566) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17114587355) (lf 13289062470) (lf 17114587355) (lf 17114587355)) (lf 3227941)) (node (node (lf 29140078338083) (lf 94562832187416) (lf 29140078338083) (lf 29140078338083)) (node (lf 175926223028256) (lf 9371972915721065496640) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214755541699262988326) (lf 7453178241490100633620) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359067))) (node (node (node (lf 614411) (lf 819749693805658123) (lf 614411) (lf 614411)) (node (lf 846773498580123788) (lf 9371783753541599313964) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027366541) (lf 2007224) (lf 14027366541) (lf 14027366541)) (lf 2007251)) (node (node (lf 1220629) (lf 1116992772206690358) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 1026919677798449204) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827015) (lf 114359544709146) (lf 1827015) (lf 1827015)) (lf 17249067233)) (node (node (lf 6375596059) (lf 1026940571136852058) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 864793387868880954) (lf 12685107373) (lf 12685107373)) (node (lf 123710025113761) (lf 127556503011396) (lf 123710025113761) (lf 123710025113761)) (lf 3424565)) (node (node (lf 15369412773) (lf 981884780365135896) (lf 15369412773) (lf 15369412773)) (node (lf 141300197695665) (lf 1035951066443415624) (lf 141300197695665) (lf 141300197695665)) (node (lf 8781695141208057757862) (lf 7453250302382673575962) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 1144030862041055256) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 1035944470044786772) (lf 13624729795) (lf 13624729795)) (node (lf 16040878283) (lf 891813892429758502) (lf 16040878283) (lf 16040878283))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 954857686519414828) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 93467883945996) (lf 13893198023) (lf 13893198023)) (lf 17114800375)) (node (node (lf 10256632915856606773254) (lf 981890277923356683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 9371981916323250487348) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287405265141786) (lf 108862657576996) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195149)) (node (node (lf 53328528744465) (lf 1035953267681312868) (lf 53328528744465) (lf 53328528744465)) (node (lf 96114251527134608856825886) (lf 9371972912422530613306) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876069) (lf 7305604284502109274124) (lf 1876069) (lf 1876069)) (lf 3440961))) (node (node (node (lf 1335443) (lf 136348502523915) (lf 1335443) (lf 1335443)) (node (lf 127555698294950) (lf 7822230229749414133804) (lf 127555698294950) (lf 127555698294950)) (node (lf 1026937276495052932) (lf 1117012562409291866) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291535) (lf 1071965575314260038) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731789) (lf 1008905281637974068) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 9371972904725949218860) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 104463537258516) (lf 6107603027) (lf 6107603027)) (lf 16712130745)) (node (node (lf 14698143899) (lf 125351037042699) (lf 14698143899) (lf 14698143899)) (node (lf 136901614297269) (lf 1026920777310076982) (lf 136901614297269) (lf 136901614297269)) (node (lf 12913153249393756454942) (lf 114360618450986) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293463)) (node (node (lf 6644097059) (lf 1144040757645852683) (lf 6644097059) (lf 6644097059)) (node (lf 140200551866527) (lf 8412697187890150195264) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099004218327990436) (lf 8560054939110678544396) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195211))) (node (node (node (lf 882795696851353733) (lf 123151744958475) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288703019) (lf 819749697698054188) (lf 3288703019) (lf 3288703019)) (node (lf 1486230763019452426) (lf 1117019159479058534) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 62129856716849)) (node (node (lf 3422740499) (lf 100064618414134) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 837768491569725492) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647124) (lf 107762206408726) (lf 186922681647124) (lf 186922681647124)) (lf 141304358953151)) (node (node (lf 12684796045) (lf 1026937272601968724) (lf 12684796045) (lf 12684796045)) (node (lf 103916399583387) (lf 1008906379606097974) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114587295) (lf 15570763880) (lf 17114587295) (lf 17114587295)) (lf 3309863)) (node (node (lf 55528894275589) (lf 1026915279751708696) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691421873) (lf 1144019866925006912) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777095) (lf 7453250299084138692628) (lf 131407277777095) (lf 131407277777095)) (lf 3539291))) (node (node (node (lf 1663115) (lf 94567328710700) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 8412580083304722071596) (lf 3288719399) (lf 3288719399)) (node (lf 13557596300) (lf 16443326538) (lf 13557596300) (lf 13557596300)) (lf 2023603)) (node (node (lf 46732801155093) (lf 102263641669690) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 1144013269854912564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1630359) (lf 91270202834976) (lf 1630359) (lf 1630359)) (lf 17248821441)) (node (node (lf 10805829787) (lf 119855828041818) (lf 10805829787) (lf 10805829787)) (node (lf 1581245) (lf 9150449853951027707962) (lf 1581245) (lf 1581245)) (node (lf 141302345375905) (lf 127556637229126) (lf 141302345375905) (lf 141302345375905)) (lf 3359031)) (node (node (lf 125905692565637) (lf 864793387331960856) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602264933595545776) (lf 1117018059967332424) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1908841) (lf 7453376403172240179226) (lf 1908841) (lf 1908841)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 15637733541) (lf 119854284357656) (lf 15637733541) (lf 15637733541)) (node (lf 8338874188302428700867) (lf 9372062998708729348180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15973761226) (lf 8560081977201117233194) (lf 15973761226) (lf 15973761226))) (node (node (lf 1433745) (lf 837768495797583924) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 8412697176895033917484) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845519) (lf 108861046964236) (lf 16040845519) (lf 16040845519)) (lf 17114783975)) (node (node (lf 18143619768341) (lf 1035933474257109003) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 7822257256844736544822) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244874) (lf 12349390886) (lf 122060489244874) (lf 122060489244874)) (lf 3162383)) (node (node (lf 12953329823) (lf 125351842578443) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405487) (lf 1144016568390123578) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806309) (lf 6272613637970259607564) (lf 6778806309) (lf 6778806309)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 98965106622488) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 8486313016404165951532) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503777987) (lf 9150612004428334268512) (lf 15503777987) (lf 15503777987)) (node (lf 17114718439) (lf 8781587032269226901566) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 1035926877187244043) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1116987273641852972) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 114359142055956) (lf 1745107) (lf 1745107)) (lf 9445854497302812360888)) (node (node (lf 120409073901723) (lf 126453166161992) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 1144014369366540342) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 104465416306736) (lf 123710025195727) (lf 123710025195727)) (lf 3490073)) (node (node (lf 15235063971) (lf 136348770959472) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751548590) (lf 9371927879724791709760) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 61029942616103) (lf 8560081960708442816524) (lf 61029942616103) (lf 61029942616103)) (lf 3490127))) (node (node (node (lf 581639) (lf 126450682494987) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 837764093523214380) (lf 3288703013) (lf 3288703013)) (node (lf 14698504387) (lf 16442818572) (lf 14698504387) (lf 14698504387)) (lf 62129454063665)) (node (node (lf 12013707411) (lf 1008906381149601846) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 9371783757939645825076) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 122055857782806) (lf 14295916741) (lf 14295916741)) (lf 140204310388959)) (node (node (lf 103364428988556) (lf 116557293158484) (lf 103364428988556) (lf 103364428988556)) (node (lf 102816351084699) (lf 9150611981338590085174) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556818512) (lf 114361960628286) (lf 193520556818512) (lf 193520556818512)) (lf 3260715)) (node (node (lf 15369281699) (lf 1144008871808172056) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744825) (lf 116555749425224) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407143526567) (lf 8560009908611962896406) (lf 131407143526567) (lf 131407143526567)) (lf 3375457))) (node (node (node (lf 9887652990688889487364) (lf 981879286095626284) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 9371810775139363586092) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 16443621486) (lf 6376005711) (lf 6376005711)) (lf 1108019663920054450)) (node (node (lf 12147925139) (lf 981886982677020730) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 8412697181293080428596) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843413) (lf 107762877497376) (lf 1843413) (lf 1843413)) (lf 3227907)) (node (node (lf 10671579287) (lf 1144034160575987719) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 1116994970222919738) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 122059750096976) (lf 6778806339) (lf 6778806339)) (lf 3522871)) (node (node (lf 56628540137507) (lf 954868679756480536) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602263833815416992) (lf 1144040757645852744) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66528037642343) (lf 909828290536620064) (lf 66528037642343) (lf 66528037642343)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 9059893259) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 1117018059967332376) (lf 12416589989) (lf 12416589989)) (node (lf 11953940565910645915652) (lf 9371954915616207143002) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130857051963562) (lf 891813893100847152) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695883) (lf 864790093830291508) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678124) (lf 9371927868729675431980) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192777) (lf 82473304375316) (lf 62128917192777) (lf 62128917192777)) (lf 16577781943)) (node (node (lf 153933775577108) (lf 105562445316160) (lf 153933775577108) (lf 153933775577108)) (node (lf 7010591510958326464662) (lf 9150422830154240180278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 114360350015526) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455)) (node (node (lf 15100813457) (lf 1144039658134208523) (lf 15100813457) (lf 15100813457)) (node (lf 106115691372703) (lf 105560633049152) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 7453223273088327909388) (lf 6778560549) (lf 6778560549)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 105562176487448) (lf 4630683653) (lf 4630683653)) (node (lf 12550774955) (lf 6863008545114027376684) (lf 12550774955) (lf 12550774955)) (node (lf 57729259987013) (lf 1117015860944175200) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718383) (lf 8191291228506517274698) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 98965375549492) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 7084369478396991160372) (lf 3959840803) (lf 3959840803)) (node (lf 1794259) (lf 84672461881366) (lf 1794259) (lf 1794259)) (lf 17181868220)) (node (node (lf 10805797005) (lf 9329049672) (lf 10805797005) (lf 10805797005)) (node (lf 1116998273120780468) (lf 9150539923744552026166) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321375) (lf 122057602613296) (lf 15101321375) (lf 15101321375)) (lf 3178785)) (node (node (lf 12013887651) (lf 810742494416699416) (lf 12013887651) (lf 12013887651)) (node (lf 9371806279240076607646) (lf 9371954901322555981888) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61029808136231) (lf 8191264172823892541452) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 1138699) (lf 136348502523928) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8412553061706957799468) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 16443015204) (lf 14698504387) (lf 14698504387)) (lf 679987)) (node (node (lf 14161207443) (lf 1035927976698888203) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 8486367063997741006900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098995421161226388) (lf 12349292570) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153061708850118846)) (node (node (lf 4228128799) (lf 1144030862041055243) (lf 4228128799) (lf 4228128799)) (node (lf 846779546229620890) (lf 9371981917422762115126) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321425) (lf 108864805060676) (lf 15101321425) (lf 15101321425)) (lf 3244337)) (node (node (lf 12148121765) (lf 98963563118616) (lf 12148121765) (lf 12148121765)) (node (lf 106115557171377) (lf 119854284357704) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 7453223280784909303834) (lf 131407143297191) (lf 131407143297191)) (lf 3514795))) (node (node (node (lf 11610988677) (lf 1026915279751708683) (lf 11610988677) (lf 11610988677)) (node (lf 11879702695) (lf 1035922479140896812) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 134705745166440) (lf 6375989319) (lf 6375989319)) (lf 2007221)) (node (node (lf 14295408773) (lf 102262098051083) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 8486511179185817124916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644833492) (lf 122056528871456) (lf 16644833492) (lf 16644833492)) (lf 3318163)) (node (node (lf 14966579351) (lf 1026943869403299936) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 9371900854828492554298) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876195) (lf 130857453863016) (lf 1876195) (lf 1876195)) (lf 3506491)) (node (node (lf 10847144912193109417990) (lf 105560632983576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5570601027) (lf 981901274516242516) (lf 5570601027) (lf 5570601027)) (node (lf 62129454227529) (lf 828755800930730020) (lf 62129454227529) (lf 62129454227529)) (lf 3375481))))) (node (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 12282355879) (lf 981901273039798296) (lf 12282355879) (lf 12282355879)) (node (lf 13624713411) (lf 1026937270790029396) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 8560081973902582349860) (lf 16712016103) (lf 16712016103))) (node (node (lf 139271) (lf 94565516541963) (lf 139271) (lf 139271)) (node (lf 16040452267) (lf 8265096202707324796972) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 87970325725196) (lf 14027448519) (lf 14027448519)) (lf 8523800679)) (node (node (lf 30238650343447) (lf 105562176553024) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 9371972909123995729972) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 12349374500) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 53328528793625) (lf 123154631360608) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823216705567) (lf 1008908578629353530) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007331) (lf 6272586616372495335436) (lf 15504007331) (lf 15504007331)) (lf 3350935))) (node (node (node (lf 1204363) (lf 123154362793995) (lf 1204363) (lf 1204363)) (node (lf 1044936280432230564) (lf 6715425585324827770924) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14295801989) (lf 1035947768579670106) (lf 14295801989) (lf 14295801989)) (node (lf 69826572574823) (lf 909831590682116158) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695903) (lf 981883683873701940) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 8486529189186280128556) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 93468420816916) (lf 15101206673) (lf 15101206673)) (lf 25233924214)) (node (node (lf 10404368998033136959498) (lf 123154362794056) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 864791191529979958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 12349423658) (lf 69825498701855) (lf 69825498701855)) (lf 3211543)) (node (node (lf 2885984291) (lf 1117019159478976523) (lf 2885984291) (lf 2885984291)) (node (lf 105015911309471) (lf 9150539929242110165056) (lf 105015911309471) (lf 105015911309471)) (node (lf 1099005867797004484) (lf 828755799320117260) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 119855827861528) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 1477237857751474246) (lf 1117018059967430756) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 7584210993)) (node (node (lf 1812111379) (lf 837769590141796363) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 819754095744565300) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 96767089967126) (lf 1744981) (lf 1744981)) (lf 1720444884563509310)) (node (node (lf 10805747853) (lf 981901273039798283) (lf 10805747853) (lf 10805747853)) (node (lf 1414162721943142426) (lf 981884781841825846) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070879) (lf 13557497930) (lf 14967070879) (lf 14967070879)) (lf 3211559)) (node (node (lf 55528894275619) (lf 954857684640038936) (lf 55528894275619) (lf 55528894275619)) (node (lf 1441187619047604256) (lf 1035933474928508992) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777123) (lf 7010510426915794632724) (lf 131407277777123) (lf 131407277777123)) (lf 3391835))) (node (node (node (lf 1155211) (lf 837764092583575563) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 864785691287486508) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13960298692) (lf 16443228222) (lf 13960298692) (lf 13960298692)) (lf 2007219)) (node (node (lf 29138736029715) (lf 1144014369970962486) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 1035926877187407924) (lf 103916265447573) (lf 103916265447573)) (node (lf 2023647) (lf 122056126218266) (lf 2023647) (lf 2023647)) (lf 17249067201)) (node (node (lf 4228112407) (lf 1035947770123173978) (lf 4228112407) (lf 4228112407)) (node (lf 1548475) (lf 7822284280641524072506) (lf 1548475) (lf 1548475)) (node (lf 17248821457) (lf 130855037943876) (lf 17248821457) (lf 17248821457)) (lf 3473717)) (node (node (lf 15369281669) (lf 1026920777309929496) (lf 15369281669) (lf 15369281669)) (node (lf 141300197695649) (lf 123152819290184) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076843046387410583718) (lf 7453277323980437848090) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 1008926169741606936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 9150621005030519259220) (lf 14161600707) (lf 14161600707)) (node (lf 16040878251) (lf 1044936279760633894) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187979) (lf 1144008871808172043) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 96766418878476) (lf 14966972619) (lf 14966972619)) (lf 16712130791)) (node (node (lf 12282159251) (lf 1008911878707740736) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 1116991671688364084) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 114360215797796) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 53330676293657) (lf 1035953265466703883) (lf 53330676293657) (lf 53330676293657)) (node (lf 96114251527134608588390430) (lf 1035930176393625658) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7047258211) (lf 7453178237092054122508) (lf 7047258211) (lf 7047258211)) (lf 3506497))) (node (node (node (lf 1597587) (lf 139647037456395) (lf 1597587) (lf 1597587)) (node (lf 127555698294948) (lf 8043591158634331406380) (lf 127555698294948) (lf 127555698294948)) (node (lf 56629748359235) (lf 1144034160576168026) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438291503) (lf 1044949475108126800) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473613) (lf 1026919677798285323) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1035922479812231212) (lf 12953460881) (lf 12953460881)) (node (lf 5704933443) (lf 107762072190996) (lf 5704933443) (lf 5704933443)) (lf 17249018089)) (node (node (lf 12550627475) (lf 125353654517832) (lf 12550627475) (lf 12550627475)) (node (lf 12953526455) (lf 1035927976699035702) (lf 12953526455) (lf 12953526455)) (node (lf 12913288357932668928030) (lf 122057199960106) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326231)) (node (node (lf 11208532131) (lf 136347495825415) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833775) (lf 8486484164185122619456) (lf 140200551833775) (lf 140200551833775)) (node (lf 1099005867796758692) (lf 8781415867995595816972) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3244363))) (node (node (node (lf 1105927) (lf 125351036649479) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 9150404810258172526636) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 1144040757645934694) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7584161873)) (node (node (lf 5570224147) (lf 954863185621057590) (lf 5570224147) (lf 5570224147)) (node (lf 12550824099) (lf 7822257255745224917044) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 108861718052886) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 141304358887647)) (node (node (lf 87971266199692) (lf 1035944471588290644) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911276715) (lf 9371954895824997842998) (lf 105015911276715) (lf 105015911276715)) (node (lf 9371954918371161129118) (lf 15973417070) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326247)) (node (node (lf 10773348923200854310916) (lf 1035922479140667416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421857) (lf 9372062987713613070400) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777063) (lf 909828289731313684) (lf 131407277777063) (lf 131407277777063)) (lf 3277151))) (node (node (node (lf 1155085) (lf 954857688062918700) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 8486367059599694495788) (lf 4228259887) (lf 4228259887)) (node (lf 13960249484) (lf 16443375696) (lf 13960249484) (lf 13960249484)) (lf 1859795)) (node (node (lf 46732801122309) (lf 954865384644313146) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857884217955877012) (lf 8412670159695316156468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 96767761055776) (lf 2023575) (lf 2023575)) (lf 1157564758855778496)) (node (node (lf 10805829783) (lf 119854284357643) (lf 10805829783) (lf 10805829783)) (node (lf 12685058221) (lf 1026922976333332538) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564843680) (lf 130855172161606) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408183)) (node (node (lf 125906229436549) (lf 1026922976333217816) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545760) (lf 1144039658134208584) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129454243941) (lf 8560199061995336056858) (lf 62129454243941) (lf 62129454243941)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 1144034160575987736) (lf 12416589991) (lf 12416589991)) (node (lf 1613893) (lf 8412724223781565628506) (lf 1613893) (lf 1613893)) (node (lf 15973761194) (lf 909828291207708714) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695889) (lf 837768490630152203) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 8486484153190006341676) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 114358605185036) (lf 1712209) (lf 1712209)) (lf 2089207)) (node (node (lf 1261025489527685140) (lf 105560632983559) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 100617327796375) (lf 8043618185729653817398) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244826) (lf 104464745218086) (lf 122060489244826) (lf 122060489244826)) (lf 3211535)) (node (node (lf 15100813471) (lf 125353654616164) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405471) (lf 9372062984415078187066) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258181) (lf 6272631652368769122316) (lf 7047258181) (lf 7047258181)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 100064618266648) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 810742498443296812) (lf 11745468587) (lf 11745468587)) (node (lf 15503843527) (lf 9371972933313251541088) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 7674755370644922777670) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 98963563118599) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1144008871808729132) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 122055723565076) (lf 14698586323) (lf 14698586323)) (lf 2105589)) (node (node (lf 120409073868947) (lf 7516782599) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184565) (lf 8412670160794827784246) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202833862875) (lf 107763951239216) (lf 140202833862875) (lf 140202833862875)) (lf 3195163)) (node (node (lf 11476983971) (lf 139647037456496) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588751548574) (lf 8412724209487914467392) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 57731273252903) (lf 909828289194442764) (lf 57731273252903) (lf 57731273252903)) (lf 3342673))) (node (node (node (lf 1237127) (lf 9060614168) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 7822257251347178405932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663171) (lf 16442884116) (lf 1663171) (lf 1663171)) (lf 974931)) (node (node (lf 14161191059) (lf 1008906378532012043) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 864790089333997620) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916693) (lf 127553416003606) (lf 14295916693) (lf 14295916693)) (lf 140204310257855)) (node (node (lf 103364831641740) (lf 116555749425163) (lf 103364831641740) (lf 103364831641740)) (node (lf 855787295844221098) (lf 9371972910223507357750) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 193520556818464) (lf 122058542137406) (lf 193520556818464) (lf 193520556818464)) (lf 3309867)) (node (node (lf 99517413499043) (lf 954862082686615576) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691323553) (lf 1117009263874179144) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 1044936278686892054) (lf 127008828350631) (lf 127008828350631)) (lf 3408225))) (node (node (node (lf 11611021453) (lf 1008900883591462956) (lf 11611021453) (lf 11611021453)) (node (lf 7449468967) (lf 954857684640268332) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 134702926594110) (lf 7449747535) (lf 7449747535)) (lf 2040053)) (node (node (lf 14295408787) (lf 1026922976333217803) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 981883682330198068) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040021) (lf 108862389141536) (lf 2040021) (lf 2040021)) (lf 3252619)) (node (node (lf 12819095707) (lf 1144034161180262490) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 1144016568389795898) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024067) (lf 127557308317776) (lf 6913024067) (lf 6913024067)) (lf 3359035)) (node (node (lf 56628540203047) (lf 981890277923356696) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 136347495825480) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 999900283084193824) (lf 62129454243913) (lf 62129454243913)) (lf 3424627)))) (node (node (node (node (lf 1138823) (lf 94567060045835) (lf 1138823) (lf 1138823)) (node (lf 15637815461) (lf 1144039658134208536) (lf 15637815461) (lf 15637815461)) (node (lf 14295802051) (lf 8486529214475047567450) (lf 14295802051) (lf 14295802051)) (node (lf 925797) (lf 909828291610361904) (lf 925797) (lf 925797))) (node (node (lf 1302663) (lf 98965106786356) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 8412724198492798189612) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750363153) (lf 84672327663636) (lf 53331750363153) (lf 53331750363153)) (lf 2023607)) (node (node (lf 1269787) (lf 1144019866924613643) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 9371783759039157452854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 122056931524646) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 15101075617) (lf 126452897808486) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117047) (lf 1116998268757803072) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134550210374361710628) (lf 8560027917512914272268) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 105557411430411) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 7084369473998944649260) (lf 11745452195) (lf 11745452195)) (node (lf 57729796874311) (lf 1144037459111051360) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452463) (lf 8560289163674697580624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879587985) (lf 1116991672695062580) (lf 11879587985) (lf 11879587985)) (node (lf 3959840787) (lf 819754093060210740) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 87970996813846) (lf 1728707) (lf 1728707)) (lf 2089087)) (node (node (lf 12684894363) (lf 136348502523976) (lf 12684894363) (lf 12684894363)) (node (lf 1531963) (lf 9371900852629469298742) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 130853695766576) (lf 140202833862863) (lf 140202833862863)) (lf 3211553)) (node (node (lf 15235113123) (lf 819749693805658136) (lf 15235113123) (lf 15235113123)) (node (lf 1581121) (lf 8486529200181396406336) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 8560199054298754662412) (lf 65427854647335) (lf 65427854647335)) (lf 3473749))) (node (node (node (lf 106507) (lf 139647037456408) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 8486340038001930223660) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415749) (lf 16443031590) (lf 14027415749) (lf 14027415749)) (lf 1666396739890462770)) (node (node (lf 12013756563) (lf 100064618741814) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 864790092018352180) (lf 169328347742228) (lf 169328347742228)) (node (lf 1827027) (lf 107762474844186) (lf 1827027) (lf 1827027)) (lf 1153061708849987774)) (node (node (lf 6375612447) (lf 1008926169741606919) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 1116992771199991862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17248821471) (lf 111063828348996) (lf 17248821471) (lf 17248821471)) (lf 3309873)) (node (node (lf 11611185285) (lf 837769590141796376) (lf 11611185285) (lf 11611185285)) (node (lf 106115557171361) (lf 1117012562409111624) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805189808295) (lf 7453232287984164061210) (lf 135805189808295) (lf 135805189808295)) (lf 3539297))) (node (node (node (lf 1155205) (lf 1026915282369413164) (lf 1155205) (lf 1155205)) (node (lf 12819243183) (lf 94565516771372) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 134706147819630) (lf 7449731143) (lf 7449731143)) (lf 2023543)) (node (node (lf 14295670933) (lf 102263910432826) (lf 14295670933) (lf 14295670933)) (node (lf 11437512784544503578646) (lf 1008905280094470196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 127554087092256) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 14966841503) (lf 1035951068658057312) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 8412697184591615311930) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 6272568601973985820684) (lf 15369789635) (lf 15369789635)) (lf 3522875)) (node (node (lf 88859811120685952352403462) (lf 1144019866924613656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033746499) (lf 9371927890719907987540) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 7453250307880231714852) (lf 66527500738633) (lf 66527500738633)) (lf 3408249))))) (node (node (node (node (node (lf 286731) (lf 3539321) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 1026937269984591896) (lf 15503581351) (lf 15503581351)) (node (lf 14161584323) (lf 9150611997831264501844) (lf 14161584323) (lf 14161584323)) (node (lf 16712016101) (lf 1044936279626416164) (lf 16712016101) (lf 16712016101))) (node (node (lf 385035) (lf 94567329038380) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 8412670155297269645356) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 90169349013516) (lf 14966989007) (lf 14966989007)) (lf 8523800631)) (node (node (lf 84022336846697872777953286) (lf 954868683179196480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 1035926877858742324) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 104464611000356) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3383707)) (node (node (lf 53330676293663) (lf 1117015861950873696) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216672815) (lf 1026922977138868282) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 828747003226963980) (lf 1859779) (lf 1859779)) (lf 3375425))) (node (node (node (lf 1335435) (lf 126452897726475) (lf 1335435) (lf 1335435)) (node (lf 127555161342116) (lf 7084360466799689891884) (lf 127555161342116) (lf 127555161342116)) (node (lf 15369543813) (lf 9150621008329054142554) (lf 15369543813) (lf 15369543813)) (node (lf 62129856897103) (lf 1044939579503476798) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695919) (lf 981883680853491723) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 1026915280557473836) (lf 12953460909) (lf 12953460909)) (node (lf 123159329751184) (lf 96766955749396) (lf 123159329751184) (lf 123159329751184)) (lf 25233924200)) (node (node (lf 10671579283) (lf 125351037042695) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719541) (lf 9150449851752004452406) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451407) (lf 107763548586026) (lf 69825364451407) (lf 69825364451407)) (lf 3227927)) (node (node (lf 2886000675) (lf 1117019160754192486) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866551) (lf 9371900858127027437632) (lf 140200551866551) (lf 140200551866551)) (node (lf 1099005867797004452) (lf 7453250294686092181516) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490121))) (node (node (node (lf 13221666949) (lf 119852807421963) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1477237857751474244) (lf 1144039658134306916) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 62129856913489)) (node (node (lf 5570207763) (lf 864791193073483830) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 9371765743541136310324) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 12349259798) (lf 46734814781461) (lf 46734814781461)) (lf 1720444884026638398)) (node (node (lf 12684894357) (lf 1008922873824018516) (lf 12684894357) (lf 12684894357)) (node (lf 11584834533905444192282) (lf 9371927874227233570870) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202699612367) (lf 13960151120) (lf 140202699612367) (lf 140202699612367)) (lf 3227943)) (node (node (lf 29140078338053) (lf 981879282806915096) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926222913568) (lf 9150620994035402981440) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643271) (lf 8191102047635353419796) (lf 128108608643271) (lf 128108608643271)) (lf 3440987))) (node (node (node (lf 1269899) (lf 864785690750451723) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 7822284272944942678060) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114362766885004) (lf 16443277380) (lf 114362766885004) (lf 114362766885004)) (lf 2023651)) (node (node (lf 46732801122323) (lf 1144014369366392843) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 98963563282484) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826967) (lf 127553684439066) (lf 1826967) (lf 1826967)) (lf 17249018081)) (node (node (lf 6375596055) (lf 1035947767908483083) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 8412580091001303466042) (lf 12953559221) (lf 12953559221)) (node (lf 15101206689) (lf 114362497499206) (lf 15101206689) (lf 15101206689)) (lf 3506485)) (node (node (lf 99517413499013) (lf 100063074762776) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197630113) (lf 1035953265466703944) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266164902) (lf 909828290133966874) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 1026940568519524376) (lf 11879637157) (lf 11879637157)) (node (lf 15235342531) (lf 1117009263874408532) (lf 15235342531) (lf 15235342531)) (node (lf 16040681643) (lf 1071957877524906022) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187975) (lf 819754097288069172) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 9371900847131911159852) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 12349177868) (lf 16040714443) (lf 16040714443)) (lf 2040055)) (node (node (lf 12282224791) (lf 1026926274868150283) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669463) (lf 1144013269855240244) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 122056797306916) (lf 122610245001371) (lf 122610245001371)) (lf 3293453)) (node (node (lf 53330676293649) (lf 1035953267949748324) (lf 53330676293649) (lf 53330676293649)) (node (lf 96114251522628260181950494) (lf 9150620990736868098106) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731139264549) (lf 8191048000041778364428) (lf 57731139264549) (lf 57731139264549)) (lf 3522881))) (node (node (node (lf 1597603) (lf 94567060045848) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8264952087519248678956) (lf 1400875) (lf 1400875)) (node (lf 56630151028807) (lf 9372063002007264231514) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503521126143398363182) (lf 1071984267011932264) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957261) (lf 1026919680415924276) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 9150620983040286703660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 108861583835156) (lf 6107586627) (lf 6107586627)) (lf 17249018041)) (node (node (lf 14698111123) (lf 126452897726536) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184567) (lf 100063074910262) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357382577569822) (lf 127554758180906) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3408153)) (node (node (lf 11476967587) (lf 136348502524016) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833759) (lf 981890279399964736) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 828759097855049740) (lf 1892455) (lf 1892455)) (lf 3260747))) (node (node (node (lf 188423) (lf 125353386082328) (lf 188423) (lf 188423)) (node (lf 3020251173) (lf 9371765739143089799212) (lf 3020251173) (lf 3020251173)) (node (lf 14698537163) (lf 9372063008604333998182) (lf 14698537163) (lf 14698537163)) (lf 7584161841)) (node (node (lf 10134659219) (lf 954863182198259723) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 8412553066105004310580) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 111060741341206) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 141304358887615)) (node (node (lf 103364831690900) (lf 1035944469373550603) (lf 103364831690900) (lf 103364831690900)) (node (lf 105015911276699) (lf 8486529194683838267446) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 107764890763326) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 11611185315) (lf 94565516541976) (lf 11611185315) (lf 11611185315)) (node (lf 106115691389105) (lf 1026937269984591944) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288199) (lf 7305766418486741418004) (lf 135805324288199) (lf 135805324288199)) (lf 3318163))) (node (node (node (lf 9887652990688889487364) (lf 954857684640038923) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 864785693971841068) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 16443490398) (lf 5436465227) (lf 5436465227)) (lf 1859763)) (node (node (lf 10182836929063844724740) (lf 954865381221548043) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 954862084565925940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967005383) (lf 12349341728) (lf 14967005383) (lf 14967005383)) (lf 3162371)) (node (node (lf 12819112095) (lf 119856096477274) (lf 12819112095) (lf 12819112095)) (node (lf 1548469) (lf 1035930175722291258) (lf 1548469) (lf 1548469)) (node (lf 1859683) (lf 114362765934666) (lf 1859683) (lf 1859683)) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 102262098051096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595480224) (lf 126451354222664) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500755045) (lf 828755800662294560) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 15637815463) (lf 123152819290136) (lf 15637815463) (lf 15637815463)) (node (lf 55531042054213) (lf 8486511200076538052698) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973564586) (lf 936849888971980842) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302667) (lf 864790093561856052) (lf 1302667) (lf 1302667)) (node (lf 62126769446929) (lf 981879284283686956) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412361) (lf 122055186694156) (lf 53331750412361) (lf 53331750412361)) (lf 17114783927)) (node (node (lf 153933305790484) (lf 105562176880704) (lf 153933305790484) (lf 153933305790484)) (node (lf 105015642742935) (lf 8412553067204515938358) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489179290) (lf 107763280150566) (lf 122060489179290) (lf 122060489179290)) (lf 3244303)) (node (node (lf 123708011454623) (lf 1117018059967332363) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117051) (lf 1026926274868215872) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258149) (lf 828752500785184780) (lf 7047258149) (lf 7047258149)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 102263641554968) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 9150395803058917769260) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177349128326) (lf 1035951067114553440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 8191264204709729747014) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 98965107114036) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 9372062976718496792620) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 127553281785876) (lf 14295916739) (lf 14295916739)) (lf 2105533)) (node (node (lf 8043618172539877081226) (lf 9060614216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 8486457137089800208438) (lf 16711622837) (lf 16711622837)) (node (lf 15101321423) (lf 108863462883376) (lf 15101321423) (lf 15101321423)) (lf 3244315)) (node (node (lf 12013854883) (lf 139646433361931) (lf 12013854883) (lf 12013854883)) (node (lf 9371810785588751483038) (lf 8486511185782886891584) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029808365607) (lf 1044936278015803404) (lf 61029808365607) (lf 61029808365607)) (lf 3375445))) (node (node (node (lf 1368199) (lf 7516389387) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 8043618180232095678508) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794251) (lf 16442900502) (lf 1794251) (lf 1794251)) (lf 974899)) (node (node (lf 10403111059) (lf 1026920777309929483) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 8043645206227906461748) (lf 169328347856932) (lf 169328347856932)) (node (lf 117112149942421) (lf 130851950936086) (lf 117112149942421) (lf 117112149942421)) (lf 140203773386943)) (node (node (lf 2214846491) (lf 1117009264881107028) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221082) (lf 1035927977370370102) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1585320401457250336) (lf 127556100358206) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178801)) (node (node (lf 125905692565667) (lf 1026919677798285336) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744817) (lf 1026940568519524424) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941383) (lf 6272613645666841002010) (lf 135805726941383) (lf 135805726941383)) (lf 3440993))) (node (node (node (lf 1187981) (lf 1008900880973791243) (lf 1187981) (lf 1187981)) (node (lf 7449600047) (lf 981879282807144492) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 134704134553680) (lf 5302214727) (lf 5302214727)) (lf 2007269)) (node (node (lf 117110136283283) (lf 1035930175722176523) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 9371927873127721943092) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040033) (lf 111061412429856) (lf 2040033) (lf 2040033)) (lf 3260675)) (node (node (lf 14966579355) (lf 1144034160575987723) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244527) (lf 8412670162993851039802) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913024035) (lf 130855843250256) (lf 6913024035) (lf 6913024035)) (lf 3391803)) (node (node (lf 10846928735012479320070) (lf 1008911876090232856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4765294659) (lf 139646433361992) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 8560145022098342395936) (lf 66527500755017) (lf 66527500755017)) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 105562176487435) (lf 1204359) (lf 1204359)) (node (lf 15637880997) (lf 126451354222616) (lf 15637880997) (lf 15637880997)) (node (lf 15369543875) (lf 1026940569324912730) (lf 15369543875) (lf 15369543875)) (node (lf 925741) (lf 1044936280431722544) (lf 925741) (lf 925741))) (node (node (lf 1433735) (lf 98965375221812) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678096) (lf 1008900882047959084) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843385361) (lf 87970862596116) (lf 62127843385361) (lf 62127843385361)) (lf 2039929)) (node (node (lf 50031738740763) (lf 116557292929096) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 864791188845625398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 127554489745446) (lf 53332690034767) (lf 53332690034767)) (lf 3195157)) (node (node (lf 123708011454609) (lf 126451354222603) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117039) (lf 1144019866924679232) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108474425541) (lf 8781388846397831544844) (lf 128108474425541) (lf 128108474425541)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 9060286488) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 819749695013699628) (lf 12550791339) (lf 12550791339)) (node (lf 57729796874309) (lf 1035953266137808996) (lf 57729796874309) (lf 57729796874309)) (lf 1144045712428351662)) (node (node (lf 14027071633) (lf 1144013270459334708) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 7822239241346715402292) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 90170020102166) (lf 1728659) (lf 1728659)) (lf 69826438225983)) (node (node (lf 10403094669) (lf 136348770959432) (lf 10403094669) (lf 10403094669)) (node (lf 1414164371814629418) (lf 8265123229802647207990) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202833862815) (lf 12752191550) (lf 140202833862815) (lf 140202833862815)) (lf 3244321)) (node (node (lf 8338730055520019054755) (lf 837764092583575576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356162593) (lf 1026926275673751616) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798918) (lf 8781559983183671934988) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133))) (node (node (node (lf 221195) (lf 810742494416699403) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 837764096207568940) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415693) (lf 16443064362) (lf 14027415693) (lf 14027415693)) (lf 2023669)) (node (node (lf 14161240211) (lf 100063074762763) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740197) (lf 9371810779537410097204) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728711) (lf 108861986488346) (lf 1728711) (lf 1728711)) (lf 1148553160883421374)) (node (node (lf 2080595991) (lf 1008926169741606923) (lf 2080595991) (lf 2080595991)) (node (lf 12953559227) (lf 1144014369366868022) (lf 12953559227) (lf 12953559227)) (node (lf 15101321377) (lf 114362363281476) (lf 15101321377) (lf 15101321377)) (lf 3375413)) (node (node (lf 15369347237) (lf 864791188308672536) (lf 15369347237) (lf 15369347237)) (node (lf 106115557105825) (lf 1144034160575987784) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394310) (lf 6494019610548032061466) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391845))) (node (node (node (lf 11610988677) (lf 1035922479140667403) (lf 11610988677) (lf 11610988677)) (node (lf 16040468655) (lf 1116987273641525292) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 81373255860236) (lf 7449862223) (lf 7449862223)) (lf 8523817079)) (node (node (lf 117110136283269) (lf 1116994971229945914) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 8486529193584326639668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 130852622024736) (lf 52232909905947) (lf 52232909905947)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 1035951066443415563) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956087) (lf 981886980865081402) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 7453160222693544607756) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 11745419427) (lf 125351037042712) (lf 11745419427) (lf 11745419427)) (node (lf 5570617411) (lf 8412724220483030745172) (lf 5570617411) (lf 5570617411)) (node (lf 66528037642313) (lf 8560054952304818077732) (lf 66528037642313) (lf 66528037642313)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p32034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492037c05d00dd112e031844a8863014c21841fd80a207f2085c04f021504260278108820f013c083407180ba01c2226c06308991f6e40087f48f5320043f247a390021e8a3b7c8010edd1cc640087308de71fe437947438ff21d0a390c7f90e411c4e40487128ddf2024377479190121ea23c7c7910f1d1df63c8877c8ed31e443b444818fb612023ecc7db0fb11f263ed87c88f7f1f6c3df47a78fb61e9a3f1c7ef0fcd1e963f787a48fc31fbc3f046fd90221bf23e8c8110fc51e163c287ec8f9f1e143e847998f0a1e623e6c7cf0fd51ece3f487cc8de3202c378465d8fee197237ec7f10cb912063d9848080231bf400846f78dee0042379c6f300211bc637880108ddf1bbc0084f4d80a23d327adc1571eb53a2e0348e8a9cff19d473f425980d209622b1c0bf0ac5169e33b85a685db19ec176420d80ae0832121c0690485395e0348e56886f016421b411180aa04422d6c6770b5916a633b85a88b5719dc2d544db8cf2136a175c67b05d50bbe33d82ee85d319ec17446b38cea1aca738c67b1ce138fe02b8e3e9ebf1b8c35d4f5d82da3bb602a8eec9eb7017c06281229eb3161c0184f578dda1aea7aac3e50d753b9e05f84a68f0315343a9c4bb0a311ce63a9873887e31f3c3c043e987e21adc1f447b18f0a1ec2387c26b015a3b9c124870e8e9701740568251006a01ba37cc0110df21d2a7a9c0c30226041a785c06702ee3c2a14fc16d0151022e045864b053d07e602881f88e331c640454f51818212140544f0b8182121c05440739e1601ca7a7c2a5015107ee0fd808a9e9b09c477347ab90161eaa7a5c05704f602a20b0c16100be032417a8ef88e3b1c740454f498d7e0e3a770c4d909f51c4e389808a853f3b8414f480d9dd207e23f9c80d0fe61972387c06f0e1e1d2a3aec567094d07ee3ae81fa8eff1fa43bf47378e4e1cda779c01101163bcc37847558f9e1d527a3c0a7094d1e563fc87949e8b06bc13147a18f0a1e82785cf0b01151c5638a808a9e871ed41e34f4184fa0eda79fc37907813cf64098777901a1dda3a9c7e90ea53cee3aa870f8f9e1c3a79cc67f0a421dca3dac7ff0f151bfe37f87b48df31f3c37c4edb89563b6a381c7030f7d3cde74085549e6b19fc3514f3390261f1640687c48fff20043ff471b8e36022a3dcc80d0f713cc608982d89e5f0ad416c4eb787821dd675b87749e5b083c18e4f2b9d920b5a794c2b505ad3c9e0ba83ba9e4b19fc791c7690f22201c3524f2185720e041a0480f9022203c7664f1f856a0d043ba88110ff61a8a78ec48901513c6e02a81790612044278cc2b51e311d3e118808b1de61d3a3a3c7f90e8d3be6027808b1df2042a78cc2d71d420d0278bc8110ee93c5616b8f139d921a8a3acc74f0eb20a72765cecb0d451c2e405870a9dc73b8c14e4f0780c201440d38f0704623c463a2880b0e9d1d763ae87469e1f06741f94f0d80a23c1a785c71310121c22784c0ad04a20a7237fc08b0dfe1c7238bc71701151e763fc879c9e0f069c0fc4f0587fa10c2781c0bf0ace0682780c06f05323bfe385875990161d6277ec06b1df7120c05447278ff21c9a77cc7270ebb1fe438b46fb8df61d72391c8090e453bbe0278eee9def1fa439c4ef5850e0c8239ac80b0e693bce40587149de31ce43f487ae8e771cec0c84eef81921bd604587170dea1c9c0844eed819e0442394c7290fd21d2238fc80b0e3d3bae37d874a9dd31d2c04586fb0e3504de03381369dcf069c0fb413781ae04da772c2991dc7022c770c75710121c4a76fce4d0d4139460338136876b19fc72843b3876a028c1d94e85814a0eda3b9c49b0bfe3a12382c7050ee53a8675087749dbb06dc0dc86729d1f0dac7474edb89963b663df86a50e071c0c4024ed78e0e3aba76ac67f1d9a1c1e383880e9da701dc2364ed18d0217dc3504ecf8f7e0ad4381876705b13b3633f86c49d2f3a5c3ba4ecb85b23b263fe8761901a1d82763c7fd0d493b0e33d8ec28e031ffc380878b07811c1e38387fb0d493b1614683c09d870afc1754ec181c60b6275fc65b05b13af633f86a49d7706cc0184eb9831a155275bc7070f0d3ad63dd84ca9d671f64381878d07853ac625585049d5f1a1c3624ead831a0f0a755c7870ed720443b54ea98aa63a9e3dc880d0fa93a960c689ca8ec71d8c1e187010f153a8e4078ea190221d7a74fc2b305b11fd63fa865c8f7720043dd4e9d8d161b6a74dc0dd0ce51cce38187329d331edc3e1c8110f853a5e40887fa9d2b1c043b782fc9d2720043b14e9180ee066c0a84e8f833201dc0a84e8d8cc23962745c28304853a2621184649d0f115c2324e858d423a0e2a98e818ffe20043eb45a58cee169273fc6e10d6539f6343837f05f539ee0d881af06b509660d78259048539e61b1835a9cef1b9473ac3690d7539ce3f487288b9f10dc2e385cf0ce539c61b082c105d139be04d80a1006106ce0d881b30ce539b635884fa8ac7158c735c487094d39a605e82ae9ccf09fc31f4e658ad61aea731c4851cc3016420184369cbf07b40ec80309cbb0dc435d4e5b8cc639661b586ba9caf06d412147df901a1f7a72ac6710cd205cc0ba831e9ca7035406f814e9ca31a8c727c6c31c9b1fec725c811101d392634186a49c8f12dc25c80309c8b1a94721c65705ad390615c8375067d38fe0da82810419) (ReplayFast.packedGroup 6 0x25fc07186c9135619fc80484a9096a253c26587b70f7e392c78b88050d42401447b88db0d8619044cf500988a625fc2988fe8a00f15ec30948db86e61b244d5836502620d5c33282c70d76236c375837f1225401636489ab00be01841a28f2106860ad446d837306f222cc489832706de1bac7fcc19d07d93f9e1b9835688a73fe44a780e31fe2038c2298ff9129e40147fe89670aa614747fb87fd0eee1ee4265865b00be01847f350059ffa12ec4b34ff988a61b244d58ff9096a3f744b387c50a4240063ea85529ff3114c07186c9135619fc07e88b30d4a1ff440287610fb23cbc2a988f70a3a14844b38fbf82621452229cff9129e038c36489ab0cfe017c03184530d421ff43fd87610f8a392c7df85070d8a259c1b980fd11663cbc47b836502620d5c15882d89f7f3fe44a787c51fba1d8407186c91356147429089670a2a03f409888b31e5e23da229cff9129e3efc4b390010a3a13642f58495104e016c26a85150a26034449885fd131a11b422985a5007e400e2bf8030a0031b244d5867f20021a927dfc6c9135619fc02f80630a423efc28350018ff6392c3608647133d3ffe29085069fbb017c03184a9096a3f727fcc49501c63ff44b38ff90faa1ee42688ffb882a3a1a7fcc0e31ffa259c7fd8ff89ffb017c0318fb909563ad675a87c69ff7038c7fd88f70d9226ac33f8ec700be01843bb87b90996196c1a24ffb8aa2060436489ab0cfe0d940988151007e1a9407186c9135619fc413805b0ffa1fec3dc8e4b09961b1425483730a320d5c06982cd08a600c27fcc0e30d9226ac02f80610aaa1474290896709763fdc3fe87770f72132c32d8fe7868a3f9c28a4ff78d923af44d54ff385060eda7f8c7d50fae1ee43ff84cb0caa1a927e7c18d0ab11b267e7898d133e209c02d805f00c6017430f887f01021b244b384571efe11ac6c68239083e109c09780308d933f3c4c686c90ef61f243bc8e9300be018c7f885091f72196c4a7842309b6038c07e8ff29feb15ec04086b7047618641328d8508aa07ac0eb812d00613fce16c88b29f9b03ec26d4fc98afe15f401846c99fe61b242a189668d933f347f986c90d9a267c35a805f00c23fc430f861d10fe26342bd86730c2a0ac411d8fc89fe7017c0318feb12ce3fd44a78fb90f8e1ffc7f94ff59fd6259c7fa87fd1fe53fd67f88fcd133e1ad4413805b00be018c03087c50a12187c30e865b10fe263404083450d2a108c2bd88f70b5611ac33982cf059a07ac22a80309fe73fac4b38ff11f9a1b844d286b70d6a392446d86971fe619cc7fa88f7074e1b7c30683549feb017c03083450cae1a927f9c05f00c20ac41638fc89fe33f34371897f133e1adc02f8063095214243e387c50f761f5430f887f01023fb4259894e9fdf12542a94fed89961324071841502aa11b40c084950ab13fae25d8fe988ae144a7f3c13111ed3f9625a85129fc719a42894fe18cee1aea7efc3630d753f7628489669fb71ed41e14fd9833606540544fd781fa0bb27eac6771cb93f4e1b983c29fa308ec30a4fcd9f9a26347e7c61d133d3f3633b86bb1f970dc443f861f133d3f261a288f69f8f15ec2d34fc584760d527e1c2b506893f0615383ea9f7f1f1c7dec7ff0d493eee15c8381068d3ee625585089e4f0a0c1a88f269f6f1a5436f479f80a21e7c3ce8eeb0e2e001c0fc4fb380ca02dc0544d339f6634cc13b8d3c99933edc664816919a53ede0b281671aa91c8e39187089f6b16043094fb384de09b46ac4fb18a823ebe25d85129eab05cc088410782ca0bd40834759897614c428941a5848e06943ac4147828e3d527d6c6f903f13d660b781a09c77052435d4e378b123d6271ace3708e611ec71a4e379c7611c471b45d78ba2175c3394fab8cf61aea7d4c1491ea93e9e13e82ae9f4b103c206867287cf0dbc17443df87ce0f7c35d4fa3890a10da7d0c4ab0a053e7e33386b29f3b0afc1744f9b80aa05e405443db87b61aea7ccc6950dc614e436e4f9784fe0aba7cac245055d1cee391873a9f2715ec2d2425f84be0aba7c6c3b707720d947c6429f80aa0a7a7c8c6e50db53e3e0be83b09f1b0b1c1ad4f8b872a02a2404c1a5046220240e64f898c7e3e1e2c086189f0b1e143a64f839dde10aa7bdc4931ef50c6618c83130ce53e0613585b30c9218ba7bfc57b0c313df62c085e49ef71b5c7b74035849a00d27bcc2b5067d3dde16b87610f120f027bac1091ce61bda1e9c3d30d753dce33a86ba9ee31c4c39d4f6f851618fa7b6c02b03dd3dae07981d100613da6084873702493d4e7a983b09ecf18642bd858903dd3d961788ef89ec706cc0f74e61892239827b0c67b0cea0cea7aac5690d753d4e14586d89ea305e47764f3b8c3a272a3acc2690eb208c278fc6d705160ee2783c5a308553c16201842a806b00d40d2806f1e7608c2780c78f07853bbe20484070ce5204614586cf0771203637186950a721b62405c76b0ebd20263a1875090031f642a947f984d61fc6056803504a21fc23fbc69d06391fd67aa81a086471d1c0fb431b863619ac191416382c63bba3f8c05d1e011c3e02e870e80e7017403947ef80a220320fdc05103f51fb63418f1e8b9f01642e7416184e605823f5c4791e091fa60ac8f528fcf01647a847e584e23c1a091c05f024507de02881f684630184118412580be)) (q (ReplayFast.packedGroup 6 0x154c3ea87dd0ec21e3c16b81c1044e0a341e08375106e0d9446c8845120f04c40a748d983821ee425584c90b36105487f4897a21e43e4198868b0d6242e419b805900ae007c00988c7112e0634455891109ea04044839115222203ac46c8cb50dae179a488c05700aa007c0098cc1022640b465148978d1643e435890b9221e0cdc02b801f0026225c889891109ea04044839109222b016400f80130202241c0758caf0b6a32da889d0f9066e1a2c35890b9112e0cc488788c700b2015c00f80130bce13d4080890701d632d465186d72223015400f80130202241c0758c9b05ea32aa463c8d3031a231a887c09d011e1a2c87c86b12172068405084a719f144360e0828d044d442e492883f031a241246cc97d10a2244445888d9129a063415980eb0aae0b6474987d6a21303ac6515107a1e6213a882c36f0d75440e1cb835f07dd44064198f29106d43fe2d6884e920f21044a3818d120d43f602c8d429ff73fec17450fb80ae015415f8320a1f3028404790f7894e351a87ac8550c3a213a879c05900ae43c62bc85e4a1df181c21550ed8142023c25350eb80ae01541ce831a8f5b09ac3f747958f2a1eb2874c491086d186e2c0861aa1cf029404a81a0a1cb18d42c085dea1c70fdc2308d5ea1c31a5c36d450d8a1a39427a4c16904ee3d2286fc15f0192042a86ec04f02ce1c6a86dc4bd082219ca86cc08f011a1014023803087171af436b8d53077e0e2a227c44f1f613da60af80c902263da286bc18d21ab3f6c35350cd9f32203414585390dc61a0434190cd075e434c4d0899d21a318e40548fd921a1434e319880c833f067c868c4a50ad9433e1b8815102aa034472850cd8c662d5a865d08b0a7220343ac90cb0c6642f2865c80d091e3e6414584a51f3543267ec856c934b0d7c4d250c786be1aea862c6930db1430e34086a0a18312cc85fc69d0ce539d63758e74a0fb195432b907ca0d71a5c1ce906aa17b12ec289901909e142ee0b79028a1730ce485350b788ae11aa85ac45108d142ce16280f705d942c62908502a15f0dc40408262a15b01dc23450ab86fe0f0a7c3c06b00d23e1a854c68d214f1ba435950a583b60bba851d08920c542863108998a13b09446d24467a13a119a7b9c6e91ee5427e03580670a2d1c4e1388712a13b026c04684a6a0c7026c046806b00ca418a849c06b00d23dfc0328029002a424a32ec65d0f7e132284dc6e50d75426603580691efd425e3fe87611e5d42560759090a12710ac23550919e460b62844c36b00ca019c844507580d60054034802720e9423e1c083b49b6309341238db0a11b1ff43b08f289c0736641248e02a11701ac03385350a2d42260ce8150a10f12ac265508580d6019c838508386d60194012801500ce0ccc83b83e502a60404840c6790d7541fe25580eb20fb132c83dc2d920f31da43e0507780ca019c0a850759efe07ba839c06500d2098a838c4b50a3141be1b5906d80ca01a4132506b8dca1b722e2c5c50ce541a61b681db04c9419e34190669d2b3a5440a5065a0ca0bf2833c2fd0d4a4196382880691b719ec46d5063894e11a2830c5210a09417e3118616a0bb009404b8110a0b71c0c2655059837606f433950578f8a1f542aa505580a2068c3775053815a02c464250518d0a1b0a827c0bd209b05bc054504b817a41260b880a884ab09e412a9047835e090a822c0c902be3be2821c5fd0bf22fba820c5f30bee17bc5f4480f901e1fea81fc4bb1f7d40f60248f82a07740a4054806706b540e67ed8e48a06f0d9435d430189221b6217cc2f90cae0c022e8c4e3081e1b642e88436a06b138c2ef5033808a0402818c5db041940be37386ba8247057c0648122a05b13d4080502b843e35d2814c069050602a2813c0dd1ca11bd602786f4a04b012401850238dc61b62810c5830d3619ca80fc2ab06d201e413150198916406280dc2bf06de0baa7e5c17506a20a0c1d84ed786a23a2a4d5ce930f1526961c882c706a9267e1c08ed692ff02040aa49678aaa24c63ec881692271eec40a48f783b60ba2429c67f1db51b2625d851488a7214c4b3845312fe1b244d5852100c6017c7ff87c50faa154c4cf893088a7114c27b89a490a7114c4d28fcb0cea1aec37489130dce25fc36489ab00be018480d88f706f20d0c3bb878907860634429501b8262406a80ec2830771406e364805f00c6018422b85190a2e378c3368613050a124c31f5019881610da80bc08104cd3fee33785aa933f126c4cf4ff78a4215527eec4570eb12636160835a88a7267c229861d1319253e3dc84c888a7114c36489ab1fee1ff43fd87b90f8a392c80b89671fba253c2bd8ffd08ae12a47bf8613050a18fc2448ffb0991405e02f80631f7214244a784a92019405625a84daa0270de41a150118ad2053a807c2c105d93ff633f857b08ae144c7fe86129fbb3f74806c42309b5402e34e84f0a00b1a7418f4ffd8c4614743604ff585660dfc17e48db86ce1aea459c36705d5133e21185aa88a7038c229897f11b6259c7fe88b3099e23dc802887f8ef23a4c79744cf904e016c02f805d00c20d94267894f0cf21aec4cf861f0c3a21fc7fa898c899f1b244d5867f00be018c7dc84ab0f8e3a4c3ff87bb05ba1a8c26781c10bd6165c20a85ad13193ff646d896701c603f47fe894ea01308ec73c48db88a6) (ReplayFast.packedGroup 6 0x134214cc09d003e39441b2846302a90586301842a801b003427b8832801b32d42ab80571946015464d8c5519521374272800d0a7214c42af855b0aba327c659815901664514238840122a21aec64e805f0192058477c8cab05e2453a006c0571946015464d8ca9013a01344128849130e43b4659914508e210f4200879d12fe0bcc38d8cb90df63bac00685bd085a1a84402873302360884653821f19420a640d1890d03ee0efc1788f1f19550a66412804d077a0cb4199829911a622ac0e181c7225d0036412800d12f925fe04e808f016602d464f8ca707c206823cec05519360274047816502b232ac4bf8c9e801b32a420080571946015464d8c55009a0bcc0068cb905621712200c057194609ac17bc221194d06ae0d581a90df9003638b879d0862003420083ff1df20bdc88342f38b7609d438b879d0862003420083ff1df20bdc17991078d421bf43fd50f78e061a822abc0a1011e153c44185570faf129c65945578a9e220c050808f00b2155c2538d668aaf220c2ab87d7205720cc050808f094e34347708d5f087640aa768c43b1abd1f5e050808f110643da398c85b0d4a3b44353867d10a217ac2fe91068aaf220c41991590aae1f5c3ff87310236459c2f5843b22c216d442d88510bfa1a94427867d21e5459e419888322b2155c3eb873102361ffc353885aa2cb129c6ba51598142023c2539158a2c715e42d3516180ae3b8468b498b8bee17f44c5515f803e004c080915d8cf644128adc6a70f4f111c3d38804a2b3220c6b98d4710663b846af83f7007a10ec6ba915907170e2c1108d3887170154668815900ae346c0d180b10716032a8acc05d00be325409f8ce2819709ac02687150e361eb43788eeb0b7a16e406580cd03ee1bf489787fb0d42216a1c5c0571a3609ac02a8cd102b2028404e804d003e022423e842f08ee35dc0fc8d6f0e8a1d24378877f0192338c287854d1ca20cf41c5515790663b822f3c76105b9178e2f386670bc5455604e808f03413c1e01180131e0d220e02c81851106350a89dc46102991fd604e808f22261fd2899c4b3201943f633f86c0922f115c309488380b2061402b8d1900aa333424b849d013a023c4418cf503420f446a8816505ea09cc0b08cdf027604e46498caf00ba030c77c4883906601640c284fb00aa33344418d6b087e356c7708caf0226216c2fe8423109d220e2f5883300b2061427d8055199a31a424d8495135e448c3538113031a1ff465789170ec2136407e836b116e26d444182dd04a61aec1f18d36936b02042364185906613ec899913b2266126c21e8439092e12740c2912292ff0f440d04185906620a44d786a7100a1ccc4bf805700aa33046658119084606143048221043e16bc6628991197d25fe2598833135e1a9c40287d90cf21ccc3fd8e4b1052028404e805721fa046c0c08159031a245c1b5897f1a2e342435d86e5136a3ff42a68d609a131824110821f0b5e34d4684899183461eb24bfcee1084625fc4c88621110544ce419849b135e10f435388050fb210e48a08d631dc244cc65b4897813e027417883b9112d454e79b86a6a2a3027400f90371ca1453e04f809d07920ee28a6c2e506d60cea8a5c76105ad425e84b86a6a29319e472c513b8872350426c8055198e32a42f5849b106626bc35388050fb244ce89190fd8226155287cc09d011e068489050ef80ba018c64784611a89231e40d86f4906702740478833226a231c35890f921de068487e84391a8213648909122a1fb1ac487e50ef80b2350c0118013087243ba88ad13311a543e646386072261231e89a883322761a3c27a9143118e45248858925120a027404781a100b2015c02a90f919fa33ac67a8cbd0b6a0bd488a892ea293027404781a1003e004c89f9141022645140808337228f01646a1843d1a95451602c9144918f027404781a11196231c89f5145996e10f465751438662442673f9108a22b4454678514180b2015466a843d199944fe02c8cfd087a33d289dd13b106539fe3458e7e920f0d94483497b8c3a25ea89ec61d125144ee891883ea1df43bc6a0513980b232bc21c8caca26f444c35d51358dd219d472c513389362372898c9290c3a24da897c10502063bca896c70b00e144ae348832f214d44a634786b2a24f10f46bc512581d61342891c849093621527bbc2b31eed445678f85e6a1f30274047818d034233ea419c83309ea43e48899115223244866778ca900aa447e0898cc6a233007c009836f0201445641980a109ea43e40479113222a129c88c511d83fa1ca4085511ba20a22c288cc055222f33e466881131965445600f801305ca040287cc67521f21abc35d5113813a023c6aac36b0341225e02a8cd305ea3552419c833112e212442e86850aa61f4c72586c10c4a2152419c83310a2180487a511180b2015c886c68d1ef9200640086c49067225c4199109221a443e34790a6a21b20d4424889710ba20ec1bf8eaf1003200440b5109813e027402b805506361a4419090a7058e0eda419c89710ba1aac41950ff86fe3abc816c3c111b31e3c40c483380ae0cdc85c8331106620ec41a82b306fe1a1c362881310321d843c782d7221a0f0244bc09d011e1a2c87c86b1066e42e419881a1112e212441d883509ea2362488c37112fd236641982b300ae007c00981011082))) (q (q (ReplayFast.packedGroup 6 0x14ac3e7872c83f70bc40fd42f7843e16aa14cc26b0b76209c3f7411785320bdc26c801f0026040417380230856003428e8eeb0b4e1ac4770879d082a126469686e30f361ef46e681170eb2127a3dec05502ba059c65e4759822e0bdc26c8299003e004c08082e7004610ac006851d1dd6169c3588ee109321b8c3ac8d2d0f3a180c3de47d78f7213323dec7d70142027c31f87eb0b761ef44d447eb9aee02cc67f47d780ae346c0598cea893f1bac11086e30a9e007c009810105ce11ec050809f00ae013424f871d0f9e14b4301863f065232d43de87d70b761afc68a47d780ae01546908cd71a2234f467f8d590346225a3dec9a310a6253224fc6e3003e004c080849f065232d224fc2210142027c69986030c7d045e006879d08f60bdc26c801f00260a6408082e7004610ac28e8eeb0b4e1ac477085eb09321b8c110879b1fba153c20a80a1013e016402a804d12d6250c4b886a70ffa200c40287b90f4a1ccc2668447022e12a424f816709e214ac34c869d0f6618fc65a8d330e311e6e371882b104220b433f8edb1fba208a37fc16700e50bde006879d05ee1bfc23d8057009a32cc6518cb708ba16d465887eb07fa1e6c3d5844a8dff00343ce829905ee1bfc2a7847b082a17ac3588cb31b82111c23185670f4a31fc64f880301561a9c4d78cb909e63c1c65046ff85ee1bfa1edc3e307b51bfe050808f0fad0bde006879d08f60a6421e8cb70f7a108c17b854f1cd90bde6e085a31942100402a8c9b02ce013478f84a1016a0bda250c6ff09413c7e24f8cb89b8301740318c7f08c232c265cc0571946068c20080551936059c026871d0f9e14b43f786bd0142027c2d786250c7e32e23dec79d053210f465b84010d62003402a8c9b02ce015c651847b0046004c21587bd1b82127c30485af043e1e7c6508431034600243f74dc189e626023dec023002610ac14c800d013a023c2a78551193e06841f291488f3b1ef43ce4c9d8e3a1f3c29547bd8532007c26c801302020b9c011842b001a147424c86af1dd6169c2f58dc10dc610543de8959193a26e2786c7030d4d3bae02c80550cda199c27847bd8532136424c86af082a3c344ab84d11dd61ef2786c4150cfe1a8c4018eeb8f4a110a774c62506fe41426e6c84110b6217442a84d10cfe17fc87b4dc19dc21abc24c4d2b8f821da416e4299853234ac77490ed0eb315948af42999a56117400680a1011e3734253856722421d6414c88450a023702774cd2b1a77028404784f3094d34ae69584d9195134ae6a3800d0026147402c8055003e451c6548f071a5a34ac2b686b7020234741744d2b9a56457a696c4990ad234ae35684fa9a3b19c433584f09a1f1c0c2644cb5813e027437586e30771325e0d387ee92f709c47864947845e390244bc26b02b2013417a83bf03ee207c774480f901e3cd2039c26b03460944039806f085e1c343a381f88e93027c010824504861d24643824719151dfe3418f131d3d1d2612482511a010e361268d228717008c00986790cee10aa006c38b001a01641c6855b0aca35246b487491af210ec24c8d608e931d241108d3a8e9331bc72c86b100ae3474637809f009a008424c8d610d760b9419d837102960d941788c97048600dc3878d2c871b0e2c006805700aa01343bf8947071a35cc6a48d791a3a334c21c84711ac2136410f915f1a1e1bac37185690346225c67d81590166088469d826b03ee1d243a38e730e2e0014085438d801a0e2c3bf89470aba25ec21c8cb5071a12646a04cb580ae126468b438d9a560e3435d86b1196a349a695c01f002619ec6954d27813e008488c84d906e20d941218d26871b31c41c68d62996b3bac1108cb49dd711c405a897f9dd619ec4bf4eeb84e2018402a801f0026040433c84d90d76332c0a0914d19ba0bc48224d2b8cf2040265acd3518c20e3626c838c92f70e2c2ae800d0efe251c04f8057009a00846368d1b1a8e35d4358897b09b2357c35d837106ca45340a5824305e23254695803704421c3c69c4cab82620b1c1ab497b98da15741c64947887a10ec6af8d7309b215748af477f80b20e2c6b4855d001a31a4279838c8aaf3c8c797449989b2457a1c6d1190d750e2e2ab849912f625f441989870bee0034050808f07163b84655438b8aae20cc4c3897b12fa17dc34086a1100a1ccc24c8825001a251c7708849022e046c1c68439085a20cc815803d21da0e2c6b940cb8162032a1c5d0ed07150e360ac8833130e25f42fb86810d421fec72588030f4a10bc412804d22c2358422385bb016635941108d3504d61c643bf838d0d8226221c6c26b02b21af436b8d4f05ea0efc1c649478aae20cc4c3897b12fa17dc34086a10ffa1ee424c800d21da351c21c8d4109b213444a3497f85ca1aea4bdc00d0aae12644bf860312f626024bfc833130e02840478ee112fe32ae6b1843922c9327637d86a6921b15ec2d5487586e221d224cc90d0aae20cc4c3884912fe327402c8d6b00ae346402a8ccd1a86261c41280a1011e129c4c086091ace127c24c85af043e08843538d0b1a6e20140d187ad0e66056408d4c9d80b2261c6a1897f1ad6028404784a71302359c35388030fc6087c11086030b5634dc4be856f0c961a042df497f8bfe2602486d157001922ae3fe87611d3d0036006879d80b232ba37dc7fd0f72) (ReplayFast.packedGroup 6 0x1c41c68d24830b01bc00680e322421d746a3818500de0034071819d2241061602b806f001a344c63180e32242015488981850d7511ce02b806f001a344c63180e3224202740478055006600ec6478d410292118c35d8d470ad206840c2c3d9063634fc17a911480df097c0068055198e030c2968d4708e2451c0c281670daa34c44418879001a015466380c30a5a351c12f8471087235040c281670daa34c444b87250e3e1c2c436914700ae344c631809f011e01342398f071a0a068c37883fd1a8a11841ef8c8f015e3e54037447380aa331c061847290f3097c2968d47087243bc6a046d580aa331c02b8d1304d602d4463418590da097c2968d47087a015c689805900aa35242af81851066261c43c88d306360dcc40789890dae1b546a683210b7619bc2f4897c90f320cc4c38d4900aa331c02b8d1300b20bd443c8d3e912f21b412f852d1a8e10f40068055198e030c02b8d1300b2041c69f88211a92157c0c28833130e21e640789890dae1b546a685bb12fa16042f4486d8a5a351c0068055198e030c677815901660bcc4368878910700e410e8d0490f3015466381590e7e0642296c055198e015c689825f10f235041fb88830e5a1d74677815921da153c2ad852d1a91220e3ae800d00aa331c0618cef02b2042243cc0a1011e129c0068463191e00cc02a8cc70186159c677815909aa1c34436c7270211209e0ac882581860422410c16702111fe61b2900e8f370a541e3475d8142023c3ae473d9f52455239ac365029d11ce26280f085e7153c39a425f80b2003404f808f18d2350c2398cf50e7a1e6c6b382f3015602c46498d3710460f6c12f42f38a9e016402a8ccd022631a417988228f37153c02c8055199a0564061811302121c9c39f80b303211cf602c8055199a00346a1847319ea0564061811302121c9c39f90ed1ace02cc0c887358aa2220a26ac0ab00e111ce02c8c690fea01642b38055199a157c6b4816700b2359c2af8d6908e615a402b8d1918d2027c02680210d7605241b283711926090c02e8033015e01c4694838d8e261c22179c05900aa33340ac80c300ae346404f809d009a064439f873d0e4e1cd43f4810705e235441e483b1067a0d247ad8cde806f1694007c66d09b50036050808f006e129c00640098b6a09ac058879f0862002400787ac831713ec08bc4b309b5003608b8059001a00f66a18d410872351a006c11707a20e3401b800d0a3a016402b8055009a1ac401e84fb0f7a13541f084f10d321a543cd818b1ada34646b3847f04ea02cc2a8882512fa262431284a08317045c1c683d10d62003428e805900aa00dc27d84d509e21a6434a879b007a0f843de85eb00ae11ec200818b0872154468b8d650b7625f20c5c057009a346c6bb85bb12fa21444d1882703160bca3cdc0a1013e18fa1f0c05919e633e421c8cf487a301640a3c0cb1ab6359c21f8d6a8197032c6b184391ae900f6006851d00aa045c1c6809d006e023c0d083d11992051409c83e1077a444c02c80570d6239b426a84f10cd60d5c10f803d08f60b94387814722c21c4621c8d1a8e1f325421c8c9085cb34d421c8d38828f0174026826b015a1d24772403d80b2015c68c8d3719261fe46854037822e003402c8037007a0b943878cf5028e32ba387c2e50e1e32b40a38cf28e1f10ec387856719fa1c441108cec8e231c3c2b38c9f087633f42b282e50a3a1aec10f814b135221e2387c43905ca0e340a38cf8807b00dc08b80591a86350467784390ace351a01bc8210a9e045c006805902ba00f46318ca91a86350421c83f71a8e14b401b8c8f0296208a01bc711015600dc038452d80b2350c23d80a1013e1e843e784310a5a16bc2dd86bd0c7e353201ec821022e003404f8059009a0084172803d1ab632bc3cd8d6b0d6221b46498037112e0dc41108365229a34dc12182f10e1e34a244bc86d104611b2436c05900aa33340c0851d013e02740a588230ada359c37586e308e602cc10f82211a1634dc0d1826b112e354465a83b705e20cf40fb87450e6a04fc0918cde9047159435d479b80b210fc6b385650f36324c0a586ba8f37016421f8d670aca027c01080ab006e1aec88c837109f20d948a6824305e234a413881a703ee44b43a241fb80b2015c34c85e4807b003408b882103f60b9435d8565019600f4200c055199610e466840cb887a3b4201ec00d0a3a3bac08b82e5104207ec35d8565071a007c00984f302020b9c2d586eb0d5e11ec0ae809f011e11b43cd8465136a0abc2008d5f21c6343469c81a3007a032a200c439016634246b1438da27232ca172c01f002619ec33c810118a907ee23d815d071a16d421d8cad05ca4464693814b06d613e4030827119220cec05581fa871b0e3410f8822871b14740c086b70ada11ec2a78823071a088422f886d029605740268ca10802329c65880b100c632e4771486d8d721adc04f8021048a052c81b8ca1194e090c1238ca49047208c65b438d8d6225fc110809f004234d46818c8d06e20d944368243071925fe35b80b1135221e4656897f1a4d21e61b8886d9dd613cc2d5886d082e21e24d4c3650e91208608b805900ae34646518d170872346c2b28821104713cc88c482180ae317435d47eb84a201ba3cec64b077e0ed23acc5eb0bee17f4428884f093f15e42d244998212)) (q (ReplayFast.packedGroup 6 0x32ec2308149018a333c65e83fd02ae3bca056c09f00aa0084030805d00be330c6408cbb04ba0d2c1214073816a11c402a8057198215a437586e30aba32f466987bd00e616bc3d6882b103e20a43ce882c80e7015402b8cc10142027c31f829919ad01c6038800d018601bc12f805700e6044c0658107015a12542b385650ab6316467986d519d63bac1fb803b087633b43a4826b0d761c4417b8322815b003412f806f00e201cc089810700b201541f0855f015a0586331865f09e102b612f8071001a01bc0398113020e0f842af81610ad2030c06580ac82c3358421c8d72815b11ec0b386f107a21aec11083dd05ca1cf4135836f0e1e0cec02e80ad1ec9032e35880cb092a1d743a4843b19e5041e071818b0cea1ac435784f51066032c28e84951dd607ec41b407380e201bc006807302c213ec41981070a3a3baa0b0c0e3022d041e35884f503f6210442885a5109e105c2f88d6280e701cc27b885a80e701c43ac800d0186097c27988410d4e1ff43dc8073087211c4424854f108a14c46b08167093101ce03887590d4e200c3d287fd0ec21fec00684f31082206c061825f00ae013422383f70076131c20b884f0cee058442e867f020e346c411855b00e5041e72581ab0dee39cc41081070d8905862798841082e213c33b80710dc614e435d80739dd61cb42d5407180de003420a807108e617ac35880730226456c42d407388e6008c00985bd02c213cc006825f00de01c423986ff00e61ac41c646ff80de11cc2de802300261bfc27981608b7b01bc1c587a70e261fd4279856900e2105423985eb001a111c3d2880300ae01bc1c5875d1a361ac412f87cf0d7616f4350895706de03ac45e471380de0e2c3d3875d08e61ac42f58071013e008442d88510d021a843fe8805100e1d843ec878f0e2615a435d83dd0e7a20ec1b8836f06ca20bc1219101078e091c1288da88f4f01bc23986b10bd601c420a825f001a01cc42d88510d021e9c350484989561322389c559109101ce02b804d19d633e42318221190a33b4019905300e511ce038806f04be003402b84730e261d2443c84f51106225c67585b51346108c4c5489780ae1d7468d85b5134617fc4ce488380b2015c34c8f7c90f30e2c0118013085621e441b857903f521e635784fb0aca15a467c483780ae1d243e785b51a361d7467547cf929a03ac88d47499aea1d7467e47138e2613d403787130d5611cc038841500b2015442084f7109220cc28e84f1095213243dc87318faa1562389c071082a008c009885b0e2610ac3a486a510061e9439890f310a217dc223473190b6008c009871308561d241c584fb0d4a1ff43b0847300e2199c34c85a710a21cb42fb88230d7615a46fc438d90921cc41c688048e773c8441b447380e2105400680e3022611cc2a7873b09f6216c39888030f4a44cc42785fd088d1cee239854f001a044c1c5841500de016402a802300261aac35788330a3a13d477584f1085621042d384a909921f043b486bb0e5b070403782e306ca4402239c00d0226212427b800d022621240ac84150186097c011801310b61c4c215884102121cb43e787490e761a9423d84730a552076255894e8e9319f434090f310a11cee006811310b61c4c4208071082a097c02c80570d4a1ff440187fb0f721e94725873b10ba1b0431185e310a216c4223473b80b2015434a853909e212a42644713884643d2383c7070d8101c6006807102260bcc059815901861cec084407184be003403780e300e21c4c37f913f190a1ac411084fb19da11848998cf700c60ff443c805719d609ac037913f0d620034061803906451bfe88986ff07161aea389c07104be10f41c5806f001a1c4c2b48749110632623a4c38b043e1ac423880570d7608841ee873d06e20dbc1b2813d1912323419d8749190602d413582f1103a4112441c19d0e791c4e89f8713007221e2389cc8508c233dc1fe805719d644fc358849501861c4c74488968e27018c02b8ceb044233b4135832380ae33ac02686090b5e087c4418ce8815f1bfc35d4071801a097c0378033071601c40579113227e08843898cec815f02bc35d86ff227e088410f8ced00ae33ac036804d19d2099c1914713a27e015c67580af009a448c039c07310f11bfe1f2915480e3003412f806f09e601c2191c251105e01ce0d1826b0fd601cc3868105064501c6057803300da12541c580c300ae013446987130d623c1c0388ceb19d225f42ae822119f61bfc676497d81c615b42989151029901c62b4855f0d760f7409e910500e20cec38682f10e4e437c085816719c91c4e1c588d3015e017421e8471013e015c0268021227e347c2b4855f0d76449c0b3837106ca01c412187090e2634ba469c4fb0d621abc89b913e918f1c04353489788e2030c0268cf7227e018c1fe8f0719d200e40d180110f62112a441c1a31f5921e610f8ce890db056405886f48e23017c02e8061013e00843888c8319160d2c1b882428e23017c031814308be3382378c0570e22345a36accf30876088467e452d8d4e11ce2558d0e871b1f642ac41858fb21e32037c055198e061400680e300de448412f8d4108721d746a3418588e601bc0068c6301c6448412f875d1a8e11c40c290f90ad2157c6a4816721de1aec02b8d13013e0134010814906e20d946478243015e) (q (ReplayFast.packedGroup 6 0x41f61ab835900d2413a83dc06700d20d6283bc4b31a11414e0468097034241da827c2cd059e00c2822c06700ca054a821c57f037d40d61cb83ec816f053c0a980b7034140c6235902f8176129a816c6e5072e1b72815c67f2121403e33b82cd0afe19ca801c19907dd400634d82090af2180c2f04ec18952196c7604fed85620b5a7f3d02d0d853f4e2bc899e9f9b19dc81b4fad994e0dfc8164fa981c64242760cec109b53e5608e85089f2318143594f7d8c0a42a27bbc181029d3dae16383a706ad3d9616383a706a925f6255897c9eab094c6974f438c0e39fa699c6e11a6533de67b82dc9e7b01f4212846c9e6f038c4c44f2b858e1bfa791c66f06a93c7e79b86a49e3315fc0e985a69e0f08dc1324f018d3219ca778c0b113213bae25a8edf8092011426d4ed19d9a04747f34ec98cea0b1c34886728e031c043514ec79d063cd2762c2c706b93afe1bf8f769a6f0a3469b4ea181d6132a74ec0eb13113a2620b84c89d0301242154e7385661fcc7634d29841234a272bc0eb0e25380e34786729bf341ec2684dcd8d220cbc18e47d18fa21fea6e0c1811fa536c615986890df936a63408ac29aef16b42d38427200535a61b98ec49acb34bc12983c09ab30b1c69ec69b064134e60e48d0b9a16392269bc181078d34d619886b29a671a2c36c4d2f85660b5a24cc365093134b61af82c707220d5a694c69b07c1349e14682609a3717bc8614713a0fa1c4a68bc1c105ad34561d386970db9344678088189a1f077c1304d0d8cfe1a14620492580122492685c2b31e55342634a867299ff1a642f4482b86d220aa4c4c9890d4933ee07a803099f319141e04cf79d921a9a676c5f90bfa2b9a675c0a5077133a62aa8e810d4133962128fcc99c30cb418d4cdf86d23dca66bc3752071334e370873c99a3002449e490580122412667c37f2071332e1418cc982ea0eda662c185078d330e3e29000998304747e14cbf805a006c0804cbd99461a9a16dc2b305b532ee32d85088ebb0dc4040875c9973082418e4cb58cea40ba659c4bd006132c67a186a4995f03ac76d4cad8cb60b5a653c68706fe1b0a652c11d02a5328e3fe88050f721f647f64ca18dc6431264fc6e50db1326e7508f7899330de479a8e971ef132567978ec91e69324e34985e88823104420285a4992306f40d785a6991317cc8614c859d461b0a641c6250be60ed2389c6a50ffa1d843dc87129903070420a85aa935f07044d4cf2b0d4d267e30185a4933b1ffc353449f8c02127a4c5c6b119dd1d76153875c8d831a1431286c09313179c3fe4987895642c24c0c031059e25fe25f867292fb42c474c84c8929f12fc086900a91a7148440748ab93560f1a44bc7c30fa5220e74987c690f3197c35d48759db21342420c2ab04cd20ee05181a0906f156474086a6905f3f0c7508f28905b0de45c4482b854e099a414c6030b4d2086024846c903f22ac724481b8f821da474f47f5884e1fae0f585aa8fd3189482847cf82d602a23dec42708d91eb63bb8e408f530de478c47a7801222723cec1df0b4d1e4615383e88ebb077c13347599a5613423a4c009123d1cf634586dc8e5b0aa413347159e7a1b0a389cebf09951c4605a8ee28ba313a42e8470f8d0e267a386c1e11ed51c266d88e028dff19e486046f78bde410a26ac27d209d02b60bb80ac806700cc26a46f1851240c236ac37f1d5d198e06b8f548b7b013c3f445658b76114a1e8c6e507a10e36160838c83f705dc0fd45118dc23a72140c2811cad143623d88f4898f04c428b449982621454338835a88f7017c0308fc288ef124c239c285015111360ce856c8803180481a43dd8c0e0f721f0c2c706390f7619c8e7e87b70e5c36d43d1873a43821c6c36106a90e2e34a8f90869719bc2f243238ce20c8217bc2c106c20d5a179c5430d910b9637186dc853317ec2fa85ff1881097e2f685fb0bf22fc212ecbeb20822f9a0fdc0df0a1907de0d1827303ed06ae25a85148317161401841578cfe3b7c360410787760ee41af835a8197172c87440af81be144472840ad891a143c2a640738b0e11543094071835a0832037c23b04c1013631286c3102a1dbc3d482fb0cb21702011c571001b17bc883400980aa01c40378009001a008c62b80af1979008e0388055001201bc8768cd122820bcc1108cc50ca22602006c00900e2097c050808f001a10542538400801b0024889805500e2097c0068cbd1996008c668846308ba3204667803308ee0ff426a87090f22112a011c07100aa015c660806f04be003423891410166087c65f803903460884662826b004602b4640402385e6094443a40098046156c2b3805500e2097c0068c5719a61ef4411804d0e220024640404d88f6015423181431996117c65d83f7199e0314280844d1de20492004c05500e2008c62b825f00de208c2b3855b19a61ef423d8cbd001a00cc055804d19aa0dc4038805500ae330412f85b508f6315c037809f011e002465f8991198a0f6c157400980e2015402b8cc104be11ec037821b00123312026c05500ae33040268221198a09ac38a870b0fd6087c65f402380e2097c200838b00aa334421e806f22821ac40068221198a015c660821f197e068c03986bb007202d413584710046004c0568c8104a213cc21587eb0b161c343a181cc815b02b402a804d0286) (ReplayFast.packedGroup 6 0x250a427c9250d2a19f435287fd0ec20b64075867d0d4a1fec725866910ba1b0430e8521109e3ff442252798d2a016402a84bb24f149ee28e880ea4f3150c278527782260f0a93ac11319f949ce02b805524e319bc3338320a4df0ad437e526d9a2616ec6a1505ba0b61a82935c2b906ea0bea934c05900ae015434d923d0cde0c927e2c3631f8947362bc805900ae473237ccfd104763c8a0fbc1a30df207da413c113104d40d637290349c6b147471a5267810211aa226c6eb089901be1b1806e8e7b1b8439e520586c248120b1c05f02c510063468400915722ac79742ab85560a8c05452578dc6495a39ec68b0db20a2c39e526586e232d247bc36d11ed498e349863d0db549861b686baa4bf0b14175525d817e3c727edcfdb0d45496e1f5904b84fe412a92cc3a1073e02a292bc5350ad940d61af9034a2df45bc8fe52558a423aba420c0751081494e02180470299494630a82810bd1493e032806b08d5493680c8fa308c9492e0868320a49347a48f851c980ce0194046809723913e3621185a4803b0d940338069012e02647c6801ca48f15f421085a4a48b15fc0e98201059206fa921c66f0cce0c7a920c201037d17662ec8672a47f0dac0ce815493bb0de44ee4fb18a2614647d88177015148f634d85e4a3ef413c8fb51cb8852472a91dc4b50972394291ccff302de48de0ba8150a3ef47dc0185235812620ea919c16b1ca148c60aa815101a240ca917c04702012f361658e5096c32d845e6522d82de0532915c031025a41f2914c4bd0825489e03392259ca202740185223825a03828a7c69d229d48862908ed09cbf07b472f521986de05540a880f3243132161bc8c851e510c3e1878672a43f14c4364511f99de447c654521d848e0f0290dc2471ef125fe34c897ea433019c018521782de38f40d0521580ce01a41ad509d8d6e05526fdce11213a37ea900c06b2401484e2a680ad242305f41ab4a3b86fe0de451d520fa3d242fa906c375158d46fe09791bea17f12ec85f520b8f02145a13cc27904fe1852904c3730769481e02485a4a40b0b04175520382ea3942900c40500611e0e31887850f0538d623c8e34959315ec56447638ec60b5a8ffc7770fe613fc1a04e5f86de397a7fac127029e05b40704b958d0e3fd25b0cb9506ea2d828fec379078547ee15f90be901734bc4058ff4a3f304ac28a51f781ea04b486050658cfe419475e4e5f9cbe47b48fb51d58d3647a43394b27a3aa2c9a8fbc0f305d52c461bc8b10a3eb100c8f651278642036c3394e3d812602441db4e399c72449c71e51f3887a350a8f8c69d12fd47be0798030a3db0b0c1628030a3970dbc21091caa3d30b248f451eb89da13843394ac9959218528f4c2cb0061393e33f8e4e8e0f19fc38351e78caa13228e5c0fd23c52dae8e580b6964f2dac1c08b26a3cb04bc28c51e3a1660bb41618030a3c303f417751df81d61a0476d51dd8d3a12fc16586729fdb1d847f651db8a3a055a8ecc08108d1475e338831c8e2b0de438a83429637329c58d86c296cb0de419f49f186ea27c2590cb6507022c828eac37f16370de458d51d3821e402a8e8c76f1029473e06980d50ce53a6e74d8152a39b180434685e4a39705c40a74c9b9e520de464d51c9834205328e3d08d1e692b262bd8619091e077c56451c586f21fa28e1c07502a147067ec80a900ea433a8dfc4c30a292b261b885a704c2180c7334abb95760e0456445b98b721bf28dec23b23770dc404081df04c93e2e1c98f8aa37308842f2519b804a466a8dbc6990bc146d633f868316bd46ce2f785f9160d46c60048868a35f04c428c464b8c9612828d6c09301220ee28d5c1c1044546a61008320a34f0d947af4ae9961a17ec57451a58be2312a8d1cb5b0d41468637588daa33f09f41dc519d86fe0f028cdc015020241128ccc3971f31465e298903ea32b2acc0e48b0ca3272364361519186ca0eac0948356a31f0d9465a518d894a128c054418b8d3219cc2c1818aa31704c41ab518989563b463fe87fb0f8a392c7688504a30f18745fd518586ca04c481f85452039460e3e18506a30307440f08030a2ff0acc34387daa04312f4810517d8a921b628bdc1e105d939ce3418e72a2f301f40aa5177856603ac16c5175823a053a4b3c9670d893db60228f6c9efb0ce47be51738daa3a8c69751719d5a45be4d582d8a2db1b8428884930e7945ae00c802b020141c60989070a2d3053c0a89167807e04028b2c0eb0eb14586159907ea2bf03ac6fc4e4f9c9e1a92200c5790801456e0c689c6a2b31a4c36d5157897a34228aac009126d454634180e31db5453e25e86729f7b148433f8fbd0f8e20548308ecd023a0dcc17b514d9d5221228a3c04302a5451628e84f0a03b0d6c80e8356a283181c85c513f86e61fa289cc8030fc6170289bc4950a3a154a7bbc11d1eed44be0759086a25b1bbc3c98418a247147436e512185660bf288dc18d078d446634a902ca22b1a0c76c88489d073a0c352506189564182889c543207d441e20f85aaa20b1a0c3408b368df72d6c37d86a08f7b01f43de51018d0e1b0a026c68700993c3678684cca1ef0acc34182faa1eb002441f401d80ce007483e50f3a09e0d52877c0bf1da52d6e33f86830d022d6a876c57f03a616aa871c48d091e34ca860c365016e0d5c854c16f029d))))) (q (q (q (ReplayFast.packedGroup 6 0x27764ee89e8964f2c9c5b052eb9c922d524efc36313bd4ba68f49004a5cf02c40d252e58ace13ea971c043253d277e73c817506a927764ee89de820f19bc30681069d6b12ac75a8502974f153490580a896230dfc5884b7b967a2dec1ba8ba6998b063466285549227244c42452e1803200bc21552df89663c0296cc0fd25b14b763c78f3ea59b026404692cca5b7082411552d986de411296bc1e310510d76035806900ce0d7433885189d2f392474b8e40a0d301940349068a5ab01940338faea5a7108c927410982121b52905c09b012e01ac033920aa5a31adc82952cf86be4852966c2290456076c157461b80d601a430d50a1a142222a4d9c9b322df187484c89989adb0ad48b74d038b6a35b2646c06900ce0b1c73c4c8781320234157498f931e340c64382471919340e124824d1a0517c684c85f0a597026404b90a307610d2e335834a9d8b01a403383a71d894a167c38099013618fc03580690c2d348e03580690c31340626c842a991701a403389a186be0d624c6c06900ce0d844c6498f991634041288d2292671a4c2c092848be33e1c49985f1125a17b449d45f18be217d44ca4933931e24cc2fd89a0a59340647d18468a58f00bc01682d0801f108c00784cea58b0d8c12b827d06b605d4054507d806204d483e47eb88521faa961c57f03ae133a960c36d03b609828c9c379232647f295fc379111e47f295ec28b0c294aee28e8fe8a57317bc50f51b3a3662bfc2f98b00a2971f7c8a586590b393d2e7a585e08353068c0d482d69e271a0c7898d2ea56f04c469652b5943a187451152b394364ac630e8a20940f281c31089c4a55f18744ed52ad84d607e2955cbd30c3a2f3a954cc71254f087c6314bff980218745ff52a5817a099a951c6650d72026490a83b0a5431a0c7ed529f8cee19e4782529d97d64a6e30e8bf4a5332f3c2fc8bd2a52f18746205295980a17bc605529381720552045c0b501150c9634d8324a52343a4278525b8b0218526eace0d1baa0bd47135035872e45b4669851106be1b9481a4fc186723f0281ad25b20694a3e2c0928d8c661852693c3751c820f041178d26a51711247da52898cf23972943c6e506d20e747e052858c66177a941c63307a110062008d32a4934924018504b8926412a940c6331a6534d63488d34a4ff1a542a586dc844b0cec112521182ee484293ec6930c661782536ca7314da1fa45374ccd809e014c666526986ca0d6c17082cf0201475e0178027004200641b290f2a1fb148487e479587f2112c3ca8418a3570e0415c833ea3130ca47ce514980d20a1492e4e099c4616d470451238cd2475a059c15b01661c7275bce4106ea3ada46cc6e524b21b72084c8d9215503260648108a1f30dac65a4faf86d605427cfd05904853bee2d189569dcb41647454ec394fe187c5fa4e958c3e187453c4e7385720d026faca351e5e297a6c2c06100be3612045c26f01153746017802d05a23bba2dec5bd0c2d373e0308269048e3b926e3c5790c02169a6e2c0b702da053a4dcc47f08ea154a17fc04f00a20bfa4d1c727104925c629a851492d7165c685458f9ce6163c68549598382342a4abc04903dd254e19b81e312a60ba435b8f9f0b4d254e33785a6929b160c21985e4928703f480d49018c4a17cc84748ff894e114423548dd86ce237247cc2a700dd20a62bd882891db116c28948e59efa0ce4303912b1c7e0892471c3271d8523761938f9c919b012490048c38a863eba405c687101522fe2dd85b31c5122f63438e951d5d1c8e1b283570cca40da05fc16b00ce02fc77d45bd848606f430943cd87b20f3435d403380661c8c2de48b18af61852447c88f0f11229614691aa90bb1b948a4484586e6448a41ac51d0aa91cee1b992688b7316047e840138b72004c48288b1124a1cec41a88450a42229241ac69d0cfa24943d386a5100e1e3c34f801300ae06341e3828d067643e407191ab13111cee33e89250d4a1ff43bb88b10a3a19a428a811d117a063441a86690d2a3efc39d885c917b22c433e89250d4a201c3c783c7100a1f642ac86510cfa1a94403878f078614743348fbf117a1a5c46e837511f122f6334851d1f7e19f435288070f1e0f0c45e8ccf06ea240245ec6690a3a3efc34e88e506f2230a45bc0b5078d22c634e80130012023c04e81a10d3e0cec88584e51be920d634e8834914b1a5442e48a186ca0d5a449c4490c25223e3bb885090b7115c28c4855819a030c2654851856a0d02427c6230e0d004e00985b98d1e3342009c69d00261e9c004867d11960acc2dc8fa9022d16e600484232261004e34a86990d3a1a3c33e84e5109e268c45e88e3056624944dc895700b2015c00f801310b6040407588510b7240fc4b845b981d6148489784ab1b8e37442dc87b690a3238c4dc809f013a016402b88ff07763cbc1c0875f1b8a373c72585bb20a1213e27286950d321a7433e866b124a213c45088bf11621a941b58851207e2294290918890a31a943fd8e4b117e223c44983810fd222da427c69d109e233472b8834909f19f435287fd0eee1d8434c8851109e23b44b587fd0f72254c897885491db139434a903f0d92047447c8f2f1e422564075885c90a31a943fe8761129a45dc428484f856619f449286a50ff6392c27286950be6213c4ac86250d82423c29088ed207e) (ReplayFast.packedGroup 6 0x18745d14f69966a187459c48458faa1e240c68ead108a1552447c88f078520de24d85ff106d1cfe13881a7046106461ba82b91c9240e483387fd100e044c0ae80c3104e1ddc3c787271c8239cc1e0873f00c209a47b480b110da147c0c847b587861ed479a5359821a03829abc6371f693bd604c91e91de94d5630e8808a41b073c0ee80309deb1a7477a92e89d9f3b3c8434ab986fe0de455c4ad3a41a2b4a9a9c3751ce52ba66768ae8a6a31a7c27d4a738af6181c3ce4a3d8c2219ca4bdce3f041a0a2445847a983821ea2394ca3d14e50326739833f01921ca44bd43018a920c029a7c3811d5d4d360c6934ca5bf19e496f500386d6400a7e0c3691f8121061b58840a5f303043a249658a9e25922efc6990bbd4a8e0608f96a50f05b4781527d812e4a8a915c32d250d36162c0927c929b1a644a6401d805200720b9c05d1b0904de0b9813692a7181c4a95213891a484a8fdc36524553ec625d8fb0a24f0b2c89340238d02008a8c2d1132309007600a801c9d7719ec8fd419f8dd6067a206c403081a136a239c6130c32124423949e993d208aa0afc0451d7503260af80c89ddb015403481af019e01140188e8b02f20d3497c8eec87af05d481443cb87960f5c35d43238cd20c8a9a6d1fd0f6a3af29a5c5530a0612542248464a69314640a1846899f7108c92385a50cda15fc26d8ce519f54d1e3b782faa68b15c42bb912ca64b0cb4372932499d3147467453438a4220029a0c68d22c60844878420b841606fa99fc4ab210e14148bac0e322e94b7696e88068b53074c2d4533d851208aa687c369054e343a3a2c489094d1c2e3a2870b0e954cee22b86190c2e19b43668512a3f33ec422c80a90a8a47e299cc6331f694cde06c82d0a66b186430982850c7d092626c82488e9f01843a74d01808e3402999c5791e014cc605e81a09f4b4b1c7d2532f848206fa996c4e719a54cae1119329850e08327cec32b1f394c9e3038fc6a64b4c4436e4eab9d560bea816c397262240b2991c2b90fe54c862a18feaa63f164c3f9531da09a19b442d531b809e046298cd08d1d7937fe6ff85e0a62f09242364bf98bf617e45fc53158dd61aea989d22f216d3b1e24b85231d8d3c562f786811e294c4637283ed07d6412c36d51f580b247d2124c047197e10aa036c06d049237ea987c02b005e35dc215530d808e3e0a985c2e720654c263028d34a3cf479c35253078dd6431a7a9cf530db94c161ba8381173d46960a8803f029d415e022804102a532ce06a8cb2912f155444b85028533148482b850484bb097414c91a50bfa17dc61f51a5853231142c5829923494c0e0178243050a01ca97ec589209948961a881fa8b533f242d451f184760d8c1324b4381f22d0a824c32d063d3a8e6978ea3194d3e6e1b691ed05d93cb621284da92eb0dc40a7496592ea2594406497592ca19fc4ba8c299846187461645df8b0610cc2ef49758cfe1a0c5a38681200230a24b2c67f12ca306c33f8c2d12ea2bdc32b8f2d142a1a9c3fe876105b203ac2798bfc9e5b19fc2ff8bde92eb1a0c33f8b47057e19ec4bc8681185225d433e86370c6a16048a791f11e5a08248c0831d064223747388e3d1f353cb6341867f06522d1a6d9c36d03b646226cec367057e23741938f2d07d52d0e0f387f892d30d941aa49658d021a0c319863b0c7230945a18c170a721b8c7cc8d15075e25a44b2861f23822a525e6c06b091a4122128c2511b6636741238daa8fe309dc3f847f78fee401497e8bcc8fef1fdc895806b25f60c6c068836b197204e41f686b50dca02b434e900520163b74163840b244a03ec27d5301941e4bfe30e8a12a5fb32e43fb912b02d60dac1f692fb213a118426d84fa9ff305dc7284bcd858e2f323fbc31b0fee0b1c1658ff91ca14bee3348671063d3fe60b5821707d132e6375836b1ff11fde65c836b25f637343fb821707d61bac2bd86ff09f532e634d8cb8a5f718246e6c6e92256373410b83eaa5f3161c8a74c9784e2325a97bc0c11cd54bd676784d0a4c319ec93052f38c4622c27ebc36f1fad4bc622d86128e7302c47714125a3563c84118873902494bbe30e8b48a5db30d430e8c3ca45b08ec30c511d80621624120904d88ae1862783c1d51e0d3c760188e471df3107426d4e1380fa10942354e0586ca42026ffc66f0cce0c724f8c1df105127ae145904c8bb302c42ec49dd93ba27c41bf838113d5238e1b583ee84a30944709824d1c09094612882491bfd1bde0ba922c84bf0d9c471425d84ba1bdc12f8bf49b9f18fc24786188e8f01941b2807d245517762288fb48bb309bc38b40cb8806032a17ac0c105e9174e06e80df0ba514be38c87b30a5d175636986728ba717542ee867287f3174c2ec430f8db2199c30940db8596036c18742f584fe3c720fec3bf1b9d002e23783f9089500160b2804f05ea001438b8ef90e8e002c0fe4005800a001c88e50259dde409264bc061192d3e1612387e483f33e140fc47378b760fdc23e84308b93157c2784123a1be1cdc09145c58b9217126f7c37100ea05525c5c5511bdd2d862599290905b20b45e04a5193fa29443108a7396aa2f0c1ba8b8a94a3188451eca3d16460e045b34a3d86fe0de458b4a3b89d2137c33949fd93fa28f4528838114e527f651d8a4f06ea298a4f8c9dd13e227f24f4c0710459)) (q (ReplayFast.packedGroup 6 0x240e891810b0e4e2a0f4c07526f5027e11792f2811f1a5436486632179016631990c480af396c7f440559d661562010c0090b51007e91981548027002407c91ee8013023c010801f00260cd4004836705d220cc28e8caa8027008400f801321720154004801f00ae016411182a721e9015600980210c0e015202cc6b10041015601090b9003d002600f80210672008427b8009004220cc28e892503d2027c00f805900aa232c27a868f09e232ac48f84a9097622cc49080e3099614843db8941223223ac15c93a1125e1a2437e857112a624a20f4c09f0382008402c805509ee13d434788330a3a13c42548009107e247c465889d01d63a8483c82da813f023c010809f1065028607e9204811f008487c801e8043008400f8009054e24dc30f88688043008400f808f0042334469d8748811f02840478f0f094d02760f48266804343ac27990eb003e00840048cd1065a0ccc46587a70d0612cc1598fa90012007c19688cb06661e9c26d809d08460f144948d392361027600f8009065a232c19989590f4d0086875805900ae015467084b3106a004c278822b0446375400f809d011e00846aa84db1df64a2404091d90dca02b40a94835803e0d9c177883503c643d6004910899c3334400480e300ae08ac11185eb038233844658e490ffa1d8416d87a7106a078c88450eb99a21d24886409f8a3a027a3a4c01f00121d24196833321ea232c44e868301d632bc2ab892111d6465c27d4ce1803e015c02a8ce121d6027c1b9927b1281443627d801f1e1f1bac1b58f0ea1f703ac2ab4e0981fa3f5c33884da8aa333bc6a485511a8d32ae02c80551a393156082816920cd24f60898c54920b19e47af4835803e015c1538e088d5703f426d45e386ca32aa00fc01f0012178c49786ab21f60dbc19b893d120a0ca44658e490ff6392c33d89371dd2250441a910b9ebe13ea87dc01f00120cdc49e89050652232c72487fb1c9624dc774869512811aae2f1801f001224bc355833b21f61a7441a5109925218848d8483589e6002449e86810d4a20143ec805900aa249488584b3106a13c287dc0090d5624f43d390f51cae1d22298c53121791aae00f87a721ea002402c80550d621aac8a184f511961d248bb80eb0ece1efc843892109ee12ec8a245e38012016402b85e321f64434668473b83b63f5a2f1c0090e76178c9d089408e7700242d789370e7644f287dc60512791cee301892e8bc7015c02c85e30c4600244828e0d1c9e1cec465501786ea487472043c586e2405a0c2c185078940e637191589c13076c11148a58582462a43ac67b1045027e02c805700aa0c8c805401f813e241400f841510ea229475d84fb0e9237540718cd10012016402a8e090ffa1ddc3dc90871242487c8cb853109760474475900b26a6232a704c0091c92232c34e90fa914b21d46ea80e3013e33443d388a50e261d22452c9050f4e027c668800909e6442c70488a5119521d604f8cd1120a0274047887503413aee07e836f09b619c417548758302002470488751195382602b8055063649cc1b9800900b2015c1e190d50f1617ac3ff923d0d4a1a044974875801240e466783731f32250200fc09d10ea007c04781a100aa015c19180590abe402a00fcdd524e6015402b8323003e350426c8ebb245d21d643a8181013e334400488cb0d06241435288070f1e1ff43dc809d011e06842af8e090e9221244909279207e25048fe88ea9c1321d404e808f09e6068243acdd510ea1d2426c8d4090eb3754071809f19a20024465868310e9375602a911f21e9229634186a50ffa1d8402b82b305ae2294658409f813e3754884409f813e375630380092261027e04f809d1cfe0ee44828009222239fc02c805711962504494837f239a38246ea5111a2224552704ce09125d44468888009119624bc2f68dd4a28b451441951398ae244e26eac05700aa37529d0c05900ae16043198c92a73f245c3368fe8a38706648e1539d8ce24e249cdc24106b5451e0239146a73308ec80483590cca19bc163817d0d7620447e8502d86be0e5c83d902ca01f184c30c82851f3d10063198400806f108c01b457f8cee403c4c041ad8afe06b42d35397805a007c80d870d23111f3e03387ce811711d40455395984214846194d97848e365a9c9c37104cd0eee1d88c9f0775363602e80631b1925a64b48e50a723025c4c683b6a71f391c26d538d87022da2924d14f24914e2e33993898986130401853878af64e169ab93349a6b181c69a5383a45a123c7e8538197362fd45fb8ae719322dc29bfc589047218529bece3f0c294dee1b1823b04c542961b690a488ef01a423b53798122029425351379d0e44dc7f44e4d86be0d52706ce491c9a329a6e9c15d02ce374a45fce2f117e38329bbcaa90c3a2aca9bac3b3209e40729b9c66d0c25412e36d904b0db94c4606084a6a2071b948814327a0d60e741939310a0370ca480d53718ce212dc25c91811fad344668887e8a6df19ac33785e0a48308e42c49240a6db1a5c29a82e4a6d7077c486488f823a223a0dfc589037d3aae75583c2a6d341e484353678b024b7a977d2ef16954d960758ecea6c71a542018301086d3c265cb8eff8c3a2e6a3a5c74b1dfe3c229b0c61d16f12dd65888b74a6bf47a401885890dfd4d76224822f1efd423684686a6a6b7) (ReplayFast.packedGroup 6 0x10365b581770a86409a065c0cb125e103237bc9111a6e0f12206c0cb0d2e10345ce800d0dee249c07a84d90eaa0dc404089b526f23c0c0a893211ca1249e2598ce50cf23be479186730eaa2444364858121ce10dc4a746f796da2fac5f48b9717c227fc57186a7031a0ad440389a90f1e07043cd83c714f218f614683c485770dc415d45d796da2fac5f48b971656249c57145d3a13a3d4c37b86dc8197003434a84b3001a19e406580f501f610342e9803120b23b740af833b251e182411445d38cf2173e9638ca08197103419d8b9d001a19e426d86951ba2173c2e986b706e21b647a986dd051602440bc82af09e24a4406585db044d174e5ce800d0d2a136c8a285d70ba618f481a83b1050e09f4111463d8dbe032c2ed82288ba71a5494884371f6e029c05283b08b9f0cec0d9804903de00c41b889110102175c87381532592049c06e85d30342173c154822a8baf4514278440d801a03f480d800d173a2dcc1b780fd0cf2443426d86951f6e4514278840d019643a42eb85db23ea010c024914702aa089c24880bd0c7a1f3a8a2c6631b892dce006914922890f461e88b72a29303f480d5145801a0dbc07e90350762029c0498b9d016e068491d866302aa136c230869509e210349ab8436a28709fc99e5131a5121d52854d0c91a7602a405d8154a06b05d48544b9d89e600360068b9d072e322c8988339206944c689884faa27b322c7a7c2ad1e9d44c6006919917390026004939ca25b00249c74477801211da3e7c0090f9d44760049388a05b00248165119801249222bfc0090afd4446004935e82bf00240af510d80124dc2825c00920954426004920c9deb002477a50f980124dd2239c00908e540d60049034a1eb00248fc43d780120f5a67dc00919f53e6e0048f9a979b00245e650f380124c3a659c0091965432600490c8831700240c5474780121d1a77ec0091df940960049024919b002446642f580120bd24f5c00913d53c760048f1ca1d7002497450d180124b12862c00923a941f6004907c9f9300247e44ba780122e9a4c0c00913013d3e0048f4e91b3002446c50bb8012452283cc00921e50aae00482aaa0b7002492c504f8012497205fc009017d40ee00491fa9f6300247d85029801247da811c00924013f8e004920e9fb3002490c4e5f8012397a7c5c0091f153ece00491ec9f5300248e54f95801246327bdc00923c53c8e00491e89e1700248e04efb80124602759c009209d35de0048d769c8f002485d4e37801240a26eac0092075135600484d49aab00247d94d3b80123f62386c0090e1934560048f0a815300240544031801200c2670c0091c8d328e1d38f98973b4aac5ce86e10cea40dc0064ca18b0e455a5cecb9d25362e74651800d22260d9430e8be517b612ac6508754973b328c006911306ca2fac5f48be117ae12ac5ce4cd18d923f42655c1db1b661fe48a88b2a994700240068f9907560ea437185391a2a203481b927d21a13286040823b19463d947248b2e973b3a540408ca3047639247b28b2a933b14d47f449418c3e29fa49bcfe309951976370915c8b2b00240408911136a499c05f81528b1b16342ca865c925f17ac2bb825c801b4c84006492b823a08bc98e47ad8d2e1eb2494c61d17a5249e1ba8683056a3b2c3f687012542038c08e8295030225d453c4925909210549a5492186e20204933815308923e5240ec58124a11e5e1178614801b00343ca83268c4f189c5f447958dc219d472e4327864e1d5630e86278c4229f2193ce9517d10036955800d064e4a742f583d10eaa17e43138ae90f2a2f6a3aacbd717d21e5c57187551d291eb6004839d26491d56915875516551e5e74a8333054e076c11643d196da17e45b8432787a24a6c00683d111960c9c30e8bdb15ce1e569b28a02864f232c1b3861d17b624ec1938b2f0d0612ac35087fd0f724c8c2c8884887a300345eb8beb0c4e2b8c3ca8b2b07a218cc5f391df13fd1e5657187558d0632bc4ff46278dca4572006c00d25550aee0408264801b0aec45982bb119618745fa8b9b001a17ac12e85951b0a082488a8b2e801b18745fa862114fa12ac0068b2f1b662b9c15a86a713521ff42cd881c801b00343418bef0d4618cc92d87fd045e1eb22dfcb2f0bf22cc215ecb9b0bf22e7215dcbd716da2fac5cb892116560aec5f382bd0bd615de1048d84857b4ce422484ab057a1474281899d0f8d0af6319869719421b7c5f0837321ae27fa15dcbd716da2484595869717d22fac255892b124e410434082bd20b61a8407187fd1d2a187c3dc87c505762124313803b0f2a140c284851d023a1b6435b84198102054a15ecbeb16da2f5c49589270c46187c15dc6810956416c35087fd10061ddc3dc87e3109200ec15d86590aee15d420c93450f2e03143aa8341068a0ddc11842bb8fe616fc15e82bb07ee44b2490cbe917d60ae41ba861f14f239243fe88070eee1e3c19f891f878208bc14690ae91db0d9c193400d8d0215c415c800c864f002434b832691d72db4465c61d16e122ce30e8bda913b0d8c9cc486984763c8c916483f84f202e41574835906a0d4442d478189261e0241ac457209a185c2c08f7a906700249c488ed00611e9e29a866d0cce144c30584ca826b002442d813522391d2633986c9801238da2d4c6330b71132e29a902285b7))) (q (q (ReplayFast.packedGroup 6 0x392c341837f194e1b5423f85d7127224d45ed85290c421c043da826f0e710a5e2df85910bbe3c24064800d052e22cc15e885390a63af2459c13106ca3cd44298b9b0c3e2994459837304760d62459cf350ff6392c1da87e90c4616e45cc48538ff6392c098801d06ca1b5428e8fbf0ce2462c80e816f001346940044297852e09742fc8ae9057a188453e808111950a5e77f8f350ff61dac725868306fe329c36a847f10a62f6c57089231dd23c4c3808b9521ee1ed414b81591321214e79a87fd0d06175c5e98ae709560acc98f8f128b7f03240068365058216fc06482c110a622cc9b3825c9167164477f85df10a6164478488b31e6a1fec725837f24aa1874475c4f317c9214e06485910bbe3c2447585eb04ba4a642fc82bd17b6214c70692050ff2188c10890e491d703242c885df1e123bfc79a87fb1c96003400e8ca70c460c9c3f6c2c116861fb2429c0e310a51fb6804812d19a116462ef8f0901922e5c2c887ed15c5232e2dc91f10c46070475147ed97d2187c53c85d70c9e020475f81c123e1175e1bf8683076a191438045918bbe3c245cb837f0192175c2c88bd71daa14842798be08baf0324160800d06ca2f3c2eb8bd70b7f04c42df45d797d2187c6558a788b7f229480e817d207d164616091848b1f14841599255101e24bc409458da5b244320d5c37102c702040a840c9a53a163406483d117f216fc2c7896b15d10326064858d001a058c1b588eb03563a5459883810c3a2b9c3f68c950c420474071841914f906ae1b5800d17da2cac57183811e6a1fb464a880f100a0474071851d0fb2053c0d58181033a2f5c7fb8be082c716340068b110bae2d8c3fe87fb0ec21ddc3b588cb0b221a0c15c8e73067e0bf417d811d04e224a4847880f08fe18745738b9b25421c0479880b102c524a63418aeb173e3b2c31092a101c62a040c089748b232d8c3fe877716662cbc55e8fb50c3e32544288181147e038c08e89748b1f2fa41c08bd48b1b23ac064858d0b1e16442f5825d17f2410458f8929057916462c780c911d600342c88bf707023cd440787fd0ff614743bb8e4b09e63c845f2811d24aa06ac5ed45918c3a16322c7c0c911d63a542c6c00d17da2cac2c785eb04ba24a42c6458f965600345f683811e6a203c3fe87fb0a3a13cc3bb8e4b17c23c8492a811d03562f5a1a3c6eb033a238a064d29d255623ac1a385df17ba325c2c7859115d241041c082b90cfe1a9484890650ffa1fec07587770ed6032487b45919256177a2c7c347192e2f742c88ae90bf22f6c255858e992f3a545eec34711d6177c595838117ba2f545f44bdd95c6325407589fe97ab19047274347a53a23ac1a38bf9208216fc12e85eb163e2f54494c33312512f5615e858c963f0e0415c867f1c1a392466b87fd0ff6201c387815d0eee1dac3c7847f23560bec79f80b1192d16362df8bf917d22e5c7068e490c924b721a3c8eb0b1a00341a3861d17ee2cbc495cf350ffa1ddc790892b23550d1e1b7800d17da2fa430f83468d43117c0aa43479e6a1ff43bb892d17d22cac53c82b9070224041da880f17ce188c28e925b26fe46fc1178833068e01ec07c8ca48bbf00345988bec8b1b177c350825d07a22fe42df858d066617ac494c68707020ae43528e4f0ff6188c3b582fb03e24dbc47b83268d434a742c8c00d1e121a0c3508b1f119616441c08b308b2324a415c86830d421ff43bb833f045e0034598908f0e1e188c2c88bdb1202496c5ec45918d421ff43dc88490b2247fa598c61d17ed2c7e3fe87c50f722f3c5eb84ab210e2124071841512420c9a2dfc5bf1655177e58f8bf907a209742f885eb001a2c442c68b31064e429447b80f91c9e3ecc31185de96630034588832703b644c22c6cbd517d62cc45ee82b90d0e12ac2c651319c9e188c1e2821521cb16048db4bf9801a2fb45fc8bf696c71a8c79a868316652c7e19381db253a003458886a721ca1ff4403828d0eee1e3c15d83c1045e2e7c58f91ab16c543961e283269f6b2ccc59887b5163d18de31a863701512c465888b1f16224c145b14b758c6a43942458fb496232dd41ba8b11166540b60c68cd686730ce4816509b8966062a658c64f196141c60708f2d00613f5e15082a901513c265958e958c3a2cba69bc6930c661b7a662c12905550f562a480a881971b941ea904a801b032c1b5800d0cf2426a1cec39d2596416a00fc01f02a524161b587ac881b39447d740cb8196003420686278dc23812206c40d0c4e103474a47e188ae41c2206cf0901960d9400687e117ea280c2068ae7120a2f940c68d37198a2cba69bcd0b0d06070431e8cb0920b0d944824b9d81c61bda3f0c7e1019618741b28beb173a2cac662c23b1ec92e761598e491a161a0c8488b73900e0704071886b8f1e1bda3f0c0cb0c3a0034571840d85821cea065c40d01961b84898800c881b032c3708be9001a4a2474a40cb973a032c496905306e2188443540cb81961f84206492f8ec2165c16b492788ae4ce2206cb9d081a032c493851d0c3a1d545b88b9b17ea2b9c5018be501020ad44d48cc503820a349c9440d819610343f0c5eb04ba138c499440d801a443400680cb173a249c07e84db082a0dbc33c840d1a123f5c2b781c10b3a1f8440186a72535249e0658b9d17d62e5c35388050fb22f8428e8eb913fd) (ReplayFast.packedGroup 6 0xc521cec39707393ea61b491c29df3009c83d41d99f524b640ec43d389ae0f4a434c36310d10c0634a830097db1ba47e04b11801a2fb2570c6e315c115f62be8b109b1b017c6c64dcd896e3be2197c32f1b9907de02881f6820f0a2c08350d180ca4342879c601268141f625d90f480db0a34036507b803243ca002c27300090d761ae907c99f74b4c67d5079a0f641e272fce5f1e6d3c063018f009f534b647d4472d80f21cb28abc6990cde455c7d9510d8ce20b84886518b886648a28c4ca511c4d46161bf8e26a3030dbc8f0515981324e428abc4330bd1455615f869b06520824190867b021a408477d42ef83c2011c17751518ce2443677c910ca29303dc77d82eea27f0b0433d8f83261a07843fc51318a963942886c2c301ee3cb47d94dd587560ea46ea505b8716152482d4e09833a48fc0688fae9243105449041ed86ca05520ecc0fd1c12136c0f681d88f9f054c87387cea1f711fc64e50e5a5722862862c25f16a217bc5ab43bb890e12241dd50bd85662c6284dca1d13ca0dfc4fc509584be2ce42fc8b34a12305d4408505f85ee0e34820c129047e02a280fc17b02f21b727dec12d221104ce0998fbd0a2e19c49084fbd826614626d4c6831b513ed679b81e103a239e279bc36f07ce0bbc07c8fb29cf30dbc0098fb305d5391e1b8812d2076054c73c814f00ea15a41ec90e71c8d00de2118036965b097c59685f3165d3c7e5e885f317a50af634f82bc83b307646704f09a19a46d2780c5791f193bfe33c909a9db347cc6a34eb58cfe1b0a74ac6771ebd3a0e4248af49ce71d7c3b58e7c8e733924403878f1c1a11fc667919d02ba1ce2694c6831a5137fe74f8b950226333a6e0c81f16a935de08990669a530acc84a4cb1812a0aba655c041008a0552652c0311f92453a64bc22d060e089a497c543217916b65688b0f125e2b721e8c5eb1f2500de2f580370b5a03d41e84c43896e12e45cf4bf98c3e28e25eec61f13a52f563758e58979f078c8c4425f84be1e7634e86770be217ac2bd8fc71f262ccc3ce8f19173e23348128407058e403a5cfc1e503a600c21e9c0d5245d0f261e483d287a317ac92386770be21694336866707a12d8e009901a966719dc2bd91dc96633b642644b11883e1692427c51d109d2ba62d6841f1aed2b8634b83af0a7e1b72476cebd100e1e3c3fe877706f24c6490d8f3e8bc723b42f14abd896613c24ffc19307d926ae087817e92530eb405443a587460e9405443158ce20c5427840ff86e2099207bc0ff01ed23e6275834a8eb719fc2908e8287a3057c26d42db8092089a14ec75b0539097e495869f05b617f412f85f917f2280c1e887d789e62f4a1e8c67f0bfa1a7c3eb88f884bf24a434e82db0bfa1a7c2f885eb04120cb4465894d04be2fe41e88ae90b2e4c62494c2db0bf217f45f28b9b05b617f434f8bf90bf23af440288070fb21e3c501818d269a3ab47fb83d106e6178c5ed48f995d236cc3aa47d781d61a944c490910ffa166432d87d691db370448348a583823cda2abc0f502bd0b6e34f825d114a0b6c55e84f31602301450c80eb0aae311c33f8edb21f6307c8cb8b868aaf3e6486683a70aae2e1a452c69f04ba1a7c16d85ff17f227fc33f8abd15c613cc94c8caf21f62f5c8cb8b6c81ef03dc018470d8d3609f413f8dfe8baf3ca44d58f3e8aef0de449442db91f217c42eb85770cf60afc1b78a19162230fc80d939723121a0407180f90e1a03f4602869d15c22efc4768c4705b62e1c1c88fbd114a307a16dcdb3067a0b6c60f85211d6a112436493030c310b6e34e82bf0cf60b6a570cae11db6311c60f90db11852c4655e857695c3063433f934d1e3e2e1c28e8521207e307a55ec36f0be217ac80d918904122534386496b8b0243122bbc57712571a7c12e45778412175c58085f10bd615dc1b5832d0f5a232c6238abd170d15de2eb85eb177e28644958577188d24ae0c6934d1d7a2e1c40288070fb21e3c7fb8ead183e0dcc2f145d792560dbc2f985f1203636cc8c4870d0bae17ac104894c92571a7c12e896b065a24ac2ff869f0bd608241e88bf915c62af698c81c104512aae07a8030954b03d4896496b925617fc34f83d117f22e5c9a689fe925f0de4727492b92560e442f183650be617c43d688cb1886307433f85210e0e191c741492b8bfe2e5c2ff869f17f227fc33f818d196124a675e88070f1e393c491c6490781232e1c8832d1a51097e15f825f1196033c19048f997c217fc61848eb8c3e2aaa465cefb11b922ce30f8a8690a7187c51846f9882a44da2efcc310c3e2a722ebc61f154916fe6c28281251d163e1b186f8857b032414b835f057a17c412e858f064d16466598f00831712f40c545298ce2339215ec327057a2cbc00685df16c61ff43b08297019216442948ae68b2308ec80f835f05820e344ef8373072637541da845120bd0af630e82bd052e0324193825d125a0d7c2c7c2a7047601bc2dc85810c32407c0ee863508aa3e2c83c42bd81920a5c15e832715c600345b187fd0ec22cac294c2b305ae070447c42bd801a177c5b180c9064e1fec7258be904760af41c6913f17cd0af611d85b90c4648241c642979e12003406485df0b2216fc14b85290bf22ba415e858f10a62f6a2c7c37f0bf2163c47545298b22177c784800d019222cc77f8f350ff6)) (q (ReplayFast.packedGroup 6 0xb9c0c585911df21724904418b8b220dbc050821f03161fe41768d23858a0b0c337836f208a443c22b8d22831719ec17080fd01f203cc90480290315164666a80a1066e16440ed8d4f0ff2032475d836f0cf63b0c73289109d870dbc82281471e7610cc0aa807b1f353aee2c881db1a9e0dbc176904503b60284110821906de099c960807b1f66455c219860f23f5353e2c88cd501420b841b783370cf616047fd80c91cde3e1c07c82e10cf60884960823924392aa67d58aa88b23028433d85911a9e1ca410882df2431353e2c880a1043e1ca61b782ed208a3aec03e804a8b2316441b7887519a9164605082e1066e171c2c0867b0b2235422e3c2bd1d85164605082e105ce038c35580f7066e19ec10c859101920ecc2f585810d3219cc25485c71a9e2c9c3948b21082e3c322c8c0f90b0219ec4c6932f0b214176101932e9ff70b044c6858103b601bc7e8823b0552277c31b4fd98c3e303a7d5c61f188939c60ed83349cdf208c6a8417f8ab6159c0bf8f9499ab028419b80f706de3eaa65bccd5196d348e1b78ebb0086007a658c5df1807188430e8a9e91ef1624051427984f20aba175c4292395028e60186c881430dbc17582c11ce226347da80a30142078c47b84f70c1232c403942eb814232d47ec82eb01e60f9c0f081d1014602847fd8fb51cde019c0328d2302a219b4333843724913fee7ec83e703c20bac079802901ee078c47b83b3014647fc12e91889fb319bc6918fb500363f6405084f7014619bc6918fb5058643d47fd86089fb3076c75d4cb1814603dc6584d219442187c4e8461b8dce3e42051c67b014626341608e71240a3ed40f080f30315028e05084f30cf6028c1f381d103c217248498fb48b9300a490e40a381421a6405182c301ee34847da85c9259a1bc430d4d218142006c014867b1d76115441191d88147028c690861b1f69348603980a38d3202842e585c9003600a43388699014613c42ae915c81470b14338867b0cc644ac0888151014602047cf8d208b930b0c3388fb5002a019482e85c91fb1380e09884c108b61462675c0a719d50bbe25e8e0281430bbc4c68fb500e60bbc4c68fb5058223dc2c38e7103c2074407b867b014225fc65840a185de02841609205131a03dc302914324c20d5c82f813f091242d2930cf6f051633aa050c2ef014213ea177c0f705de414c7da42ef85de01ca8fdc67123f549460f1890ca47f01ac2058fb485df494407b867b0d764984177923f24e700bc0168409221e076c8cc92f907894986927926724bf3ed492ec58724b34c0c4a9525180d611547da523fa5a23ed28a1c093012a18fa658d1430c7e32c44f451a18d0e1b0c9a388148a97152c6085181847e254a37dcb270df62c825bdd295181d2c865bd8b2106f20dfc58950f5845a43d41144c0380d20264601510f8c3248343094f739ee6243279dc56924c1087610e8f3b139d3eae3768faa9a33443c68c517d8c1227a2895c16d247d443e2ff85fd14313dce811900e9e6f029c6584ebb85823ecc9818d209cf310dc8749019014e16f272fc0a301220aba2e6c22d0446173431f4d9d8d2a18e48be4d218cde254c7d94c1d9a464462601c58707e639bc31f495388aa186246ec58126ae34821b3c5f90be6300c76d8c1c85ef04a41ca82f6866b4ddc30f862118890cce121920e843b187c3108a1883cf0af494e40f786ce19ec98a80f70d3a0ccc4a1867b11ba13ec374912b1b3a08741e6833481ef4684851895301ed075679b81d503ce39e24a9c33306ce3ed40ed82a7005e460475d40f781ee254c19980f71cbe13ea07bc367066603dc17580fd221e0d9c19980f705d603e407990a31ee647fe33d860903163ed207bc0f724a13aee8ff84fa81ef0b0c160866f0cd619c419983670cf63aec07b900ea21f443c27d525189f61ba446d52499eba1722923cf872439119e032806b08cd452683186c88b0710cc2c192df058a0b0c8a4523f9eba497c088510d9dc213ec88682ec8b8f171c51d523d8a0235c2919c4610c22098a6a8ca3b028d353e6a88d4ea43b16044bf52198d321604908ca3b0bc925fe4bf818b006138ae80c90e9200d383e2329019028d382e016842a871b09041c64cd5a4ea33526a8cd510872354a690d0470c3103de177806b080a03da68cca210bf6286a07bcfb301ed16c62d885b30b6a38aa2d8ce0b0b62383a681cd031a3216c469051ff8dd23df48ff520f9b9e1852906c28504850fce30a861700d61b2219ac367066a1ba41f95209808e10aa681c5b31a053fee20f8ffaa403121498851ffa6560faa76cced91a951c2e0d1870b255947ee33784128b0719bc2c1858501ef03dc1754f918d1a0cdc7c851f9931633f2626cfc91e461bfa558cc4d0c3e2ac23e8c7d10d4547de69d91a4a3eb1a5c2654287850e47ce14486daa3df003c21192c303d644b28f6d08715e947a684391e39092038c49047118a3e1c426d8c4ab1b6146c681d91b10061478630f8a2aa3bf07547cd51d5973e20a28e6c22f2355397e75d92d90842397a8e5c4211f65470e00784cf238303ec07a8fc8a36304b481a90f8a33326d481191d88a97187c54743d58a960f528c6cb510c3e291a87ac27b041941ee52a861f16f11aae2c686aa9f830dd486b45d183c60762180c3010ba11c3613d870c8fdb26343f643158cd6) (q (ReplayFast.packedGroup 6 0x134092863326fe41a41b681db0cf6088410c826700fe455c92340f9854208e40ec80f9002601cc22a927324cd07663e78154824b028c0ed812505821fe4804813f23e1049609280a31b66013433d836d1ebe4d42092c0a31b66013433d80f706da3d7c0ed873b01fa1aac859866b0cde21d48a28abd125e44c45b540a38146078c0928329057e0f9a092c0a30af6494484c804d0d3e19ec092836f2215074640684fa824b19ec175907682071b2492c803081e70fcc03486c925e200c2051c103024a250c08182bf024a03dc33d901b07ce028c34d82091a7a0c742c08eed22aa4a348ac40a382060afc09283e703a2406c07c80f30cf607644c68b631942028c88c41d9820604940ec81f5857e0f9c0e8901b01f203cc84980a324b22d8a0ecc12506de19ec7af81a4828f124c99a4103809a051c092869f020606961b780f720a6497a0c4cb510be62d3a0c1c1830c3a188452f418394b6187c5c341258652013409281478dc64572092c0f706521a7c0928147043a03240c1861f170e30c48168b508307296c54e902d148d051e07b83290d3e049410e80c90c3a300c310818d14be335c52541258cf601341b08f5f0207263402681031f6a19ec1608ca08207013408187f901ee0b044c6867b218204b46508efa82070b04026867b1942013407b82c10206038c07e80c9024a04fc098898d01f203cc36482e70062051c9978241071a085410c8373030606241b386832189062612890d7153d060e4e790e504a104961608361131a19ec1ad82411942004a081c0f7009a187406482c101f2263433d810306e60e34650903a8207040c2ef821d0c9a022a081c6a7100e1e3c1e08295153a435c4e540c98192187c2e340c994de187453540a188ae42b483e409d89764aea045c18d00a9013606481e301ee028419b92d724a23f1c11082e3076601340458c4b144226c45e48b5d18a22c9c4d68b910d0a0ae41b785d1181e040c559809d25821184117900716ca188c3be881920a1040e04f818d0306062420a8103045e1c242308f7e82070ae45b28eb70ef21df414787bb1032212458d90fb1d5d027e8fe91930f12188c3bb89471161022e02680f705c60ecc06481e31f8e17ac96b8b5b0d461ff440387770f1e022c5118b9317962d7c1ba92a11c820f040c481a51a0d022e07b80a1066e032496b8b5b03c63f1c2f586a3100e1e3c3fe8777009a0b8c1d992510af621d41108415011614ac1da880f0c4611fc4589007045e13b4230862d0f6a0f040c0815d01620dbc29583b322ba117437681510a9e04743318d532026333447d84a081171a8c3fd876b1c96200c3d28b9b178a2c945b4891513f6246484783811d5e0ae462a82fb0b7611040458e20809b032405081e31f8e088419b809f009a187c1e28ab6809b03dc050833705c6027c06492d724a2078c7e382210ba210540ec8b271f8e17ac1e2861f14c22abc4e88a4d151a0ae434287e91a2201340fa8813102a060c0f987770f721dbc42482fd020604920eccb270af62f1c3f488130f7207645d2884917620b0e22784572669027e07b82e301924b5c92880a103c63f1c11083370bde027c2e883c506de3f1c2f584150af619ec1a080e305da19c433582c3058a109c7b9434196b61a8c403878f06820a5437d83c086831a8c3fe877714c6274c5278a8f13fa0ae41a090d71db60474551921f1535027e2f780f70142032496b8b5b03c63f1c2f586a30ff6392c3fe877705c6088430f83c513fa1a8404f83b48d4327f43f48a5d1c8229222f7c0f70142032496b8b5b03c63f1c2f586a30ff6392c1718221078a187c4fe8a6c8b93187c55742e381ee032492881e30ff20d842bd82c105c6011c84c80f3083e00c22e3c621177d164694b8c4a8a570de41bf8b1889db2e345ab8b1f17890fd630e8bbc877323ac623436786ce2dec76d8c250bde307a171d32f048207fc0f042e18cc640740bc835685bf188430e8ab483cf160430a82810bc107861aa83b903170d540ba835a828f2634009858120b9032666a836f01420cdc0c5825d0c12153c07b867b0192079c8228147082a16440e881db03c20b7c1708b7523620b8c1fa8eef080a19f427684e509e638e471a86bb0ad232dc6e98d712566112c35287af0ffa1ecc3dc852b1092281a2c8c25d0c121fe417083b306de355c4ee8f3b196e1026331814e85c30ecc12e86090811051e1b78cd5019203dc05083370316079c12e86090cf60b840ed87f910460ecc0a38d5709d63cec2e442e186de3354064904501ee028419b818b03ce0974304867b0e5207440f082df05c246c41d9840994a2355a170c5871aa20b842b386a124510b862c385908193028419b818b0c1203dc17380fd01f203cc06482e124123be4204845500e6186499a91431c7e122411391991f2d032615e80c9127e171c3f6806f04761b2413f8dce85c303cc07c80a105c20dbc19b818b0c12335433d88f71cdd21d680c8e610c250b8e0508cd505c621d25bac4f31e09164680c84852669062e0c581db06de1644176866b19aa41146918b75078a24440ca8fd69a47062c0ed80a104420f122c8c18b0b2233541b7867b01fa03e40799209005e208c8cc418b831613cc66a45c9996e27720c5c59103160dbc2c085c924b2348c8bd842a8b931a6489f418b814203f433d80f905c2) (ReplayFast.packedGroup 6 0xf3473b836b25aa244453180f50812107426b803125121b2411c937f215e0aec30c848f1cce0f8c0d885c51a9510260cf83cd122203d41b58a6325aa499c22a803104721e5a1e6c409033e19e41b5858b081a40dc1e683e5191614a4336858719ca2682294c679079a322c1ef819903260dac17687470e76183c22a8e4d0a5241e2206c409033206740c98a51033e19e41b5869f0b16428c3fc841d057a27f435d83e50966297453685810d324d9c206900f204e11840a94a6d8c1239e476c4a5d8ac6118c22e8ee71fd2007c05384890056090c30b49fd8ff213640cf47f9833e045c204819d03320514235846d08a2129a204c19f08121d1633c8bd488130dac0cf8a6325aa294434f858b09660af43fc8745083a3acc4d0936708120e4c4fe920f1e4e34040a749fd8cce1b2452e92228e8b045c07a86c90f021d149b38eb308aa462a3a2ca6d22861d123fcca5106d61a9c3fe87770ec2162c30e8943030624a43fc838113f929b63048e0e94c703ec8bc4a5d8cf203d407d86c9241e09041a68a5b99c21d22528c85d033d2886068922e88133d442044a078332064c04082a7105642bc11a80a908a2499c8ec904f133b01cc7404797854e42ba30dc61b26f51e060398615048200c23a3c63705d91cee30c8241217638fc2328957044514fe65581ee8a7b0dac33792150b12161c3a3903b0a7a011c0aa453d8b12161c3378e4d0e8e184423544a388ae46ba0cfc19f26a10bb630a8613047e0bb2099c457122e40fc09881330f01103622b8917209a18dc23b90bb266a145c09d90b4873b115c0958516833f1cec0ce86eb06d61aec72d865f133a067c29e853f0f660d1c1ce910300ee10320cfd089089a067c25188d88e771cec040819d06d648c4415473b833a1bac1b586bb1cb6199435387fd0f721f1431087970e76147450383730d56203c547933f15351cee844844d033e128c7c58cb9068e2284094873a8f2f18843758e8d0b1618740c189290f2e2ad2503c6eb06d61aec65c8347044231c24fecf2f22ea2142004c13100123efa4d0c9a12075277e3318111059e22820c5c4150b3901fe1b1823b23e201fc03c873f00ca3acc83c818b1baa0afc228861680df0d8c11d806f23e21cfc032807f1d6641e467580b893bb187457a4835a3e220d403f8eb2935708ec0f049a1848241e24c6c51d273d254e2fe858b0579251e6978a28928718743108a34927f188c2dc458da1fa1634858492f88ae48b4434866d0d5524a6310861d1495245625a88eb922e3fa431191da8f2f3cd43fe8777211e46ac311879691270ad485e4595859a165243ac2c710691b663718ae10d2e0afc36c90e10a7a24a241acfc51ad201ba092c5a90249165e3b687610b2e34ba419c22f193120b630f8a2c8313097c0c447f9956a34e45af47cf8e2642523d9c2ad054a428c05442ef8cea0bba2cac589265d16161b8859480430064010420b8b0a082a3d7c58723011cfe2c389528e770f3c89e47299b9a41c2112c04d04491c260268f628df7427c41946ab906a40fa010c02700411a8605393868d37093c9aa40b98172434232ec15501a2480a325c6831679186e11d88691342163c2478cc48bdf08ec7e889df0c6e483a2eac26f0c9517462b88db08b8f0d947b2458d8c46224a210d099121a2ccc21045838c3e2a02295c201265d13b60538e84885319b48e084da884310a42108c4c889f005c07d801e84170b24105444192fe00c4338843309e110360ce8e0908190fe633b8bd487cf3acc01884d91c8d0ebe5bf884916f10e7e7418aee871b47b4577436f88ae245c82682390062447428c8fe901ba17521b6c27110110d9e2f58fc686c31b6c36e84dd07f10d0631988b0866f0ebc49443338ab63e541d682e486533d34788873e85db114405442c5a51e3b9469b42bf8c7618e405441dba3be00c20d2c0b9029903f6372839f24c503e61a2935d1f71028e22b885b0a2e19b43668916809b03e407b80a31f22186c35b86e1009a3e749689154814703e407e82bf0cf60ca481092d71b66028c8508fb481fb0b140d280fd09f5069616284fb034a076c1b682ed01f23e1c8a841a58146069419a41258dc618cc92d8059207208d409242c581f2434c02641a5a5ae03e607b867b01f20cdc27b836f20a63ed40d282c10b0e0bba0d2c0f9066e13dc1628db303490b1607c865d0099078e7ca846881f303e41b081e3179e36cc16241e381f2078c0ed82fd810247c20fac07708d5078e0518335009a03e41b085d11d2a13ea07cc0f9009a0ca46d982fd03e903e61b780a30cf63d7c07c83350cf60dbc7af80f9034a03dc82981e3221a494207cc0f706de414c0ed872d01020f1407c82ba85fb028c2e892d901fa1634796836f1b9a39c47bd42eba1b611aa174c0a907aa0ebc4d542e3884e16aa162c0a306690ae64168c48852f0804102833284a31864309863b208d07662738f5283a3083499491f2824b14fc1d840a3814607646d9804d024a4ce40e8923f1265074605181d906da36cc02681250b0218cc834869f04a2085c649858303a1094605181db01ee36cc092882920d2013434f829706da076417490a52672099c22f8461007e3ecc205803c83b3028c6d9804d024a18cc9bf85810d2641a41b681db0cf601cc0ec8d85042a099c03f8f9b239e00c20ecc0a31b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dd43aa4585893e2fa419c8bf706f22e6c3108cdf14f9127e24f8a0284e31a34138449f8b0a1ba45b884f717ca127c1978b9b031a15ec738449f89ea2cbc19c8bf709ee2f9424f8bd301d61a3c7378b9b0c0e429a742c68705f647447574e6f85660dfc8b846e989ee19d45f28e6f17361ba472c4e6f86722fdc15a83791cdd127e198849e9ce30b1c19c8bf70cea3cac85f8bd317b603ac472449f9406127c19c8b2f009a2b9c15984f517a641fc5ed857b05852fb60e08fc68c4f0dcc5f68b9a893f18048b181c1009a2b9c24f841509ea280c8b28bd2867316147388b710d16189c19c8b9a9d07138c87946278c4e2f4c34586e1140639dc27b8be48c4f39c43138b709cef03ac4228e678ec21ee47334e7189ee2f940268ae7056a1a2c370800d1a6a181c59790b914062e6c1ba8e6fa2e213d40758bd28b0b013457343a3801a2fdc33f825f0d461ff42c283a317dd1616006825f17ee19fc35187fd17d22b9c3108a7d127616040408e6f0382471c2f38b7101c62dd49c1937b09aa24421d1cbe90ae200345fb8ae70c4229f412f87df1cde07048e38f150bce16745b882b101c610547e283a30b0939be040800d0d3e0aec8f8822f10564e02733c2d90cb63a82730c6e11a6907ae3518f350d022fca0ebc1eb03ae00c20d8c1b1266d076634586e109ce07646694433883a10cc2094e5b8cf233944b54cf59a8a35242808cda8083010402280171956415c00f823f017d33ce679843b19e939560d7804d03dd3936804866f2459391e7bf86a1208d39063758fe09c730dc4988826691ef4c8447b41d982f207621e6c7fd0ff61f14725858c8267115c0999267079938d61a782d0907705bc0b88cd28c7f439c8a1883b0c7d388611a82649b6305546d881529c17005c7054e0fa1ce3b9a704c27d0a2137560298d429ba71b849844a6b891218fa3f3ca6b1d4a2a722f4c7e70bd136ce015801703dd35c612f83b48e9f03843a441a780a2069a138c6010d65069e0d382710e9d343e2908ea9210d23966b88ff68843077c1538d0f11ca13ec0ef84209b6305ac9984d719d4e421a5dec69d1779288688e8ffc8a6f0b2c510444d8dce34d2199c33324ad0e6e3758f0f07360a947a785371f2a11326b4ca370c3e2c326abc58317ed35462bd920e9a9f10547c94d3d8d0a259a69cc8212221348e22491829a0f49740188b9f1263109c48646c18af6245a245c55312621b02239c48b08e5335656c818d13ad33363488601093e458c2bc8675041243c48938403173d2f5e588852117ad331620f84271e4532e609f8262996f105485b4c939caa48ea14cc4ab053131564da91d9082a11244be4c4d89524aea2f7c4e1063107a61638fc5164e40241d18bcf0bde0aa40f44bcf8b0e04b4364910900f647c25dec2cb24952ec6087817125f6402a5d2d12700610cbe163839106be0cba0e7c2c9039d27fe07d914709b50e6e1b5839b13fd06fe1648201036641640df4b938b0210cc22a8b9291ef0b0c42d812f11ed2e4e20e8412971b024c03b845703c52dee22a92668bdb2c342f68b0896eb0b1c7e243cda16e0f348178e8687c31a5c1f04b63a2863e5a593c2c7074e3f120e7c1cf24812c7e7f48457028d2c6e1048d3c957b01140f74a6d88a216f2531c2c70a5529761578e692525294611c86fa944312fc9ac433395c21a5c1994a07a23a3fa24fec015005210ac92746f989761be21f0c3a707c1254e1c883e092530d9479e89a11043107422a84648ff310ac90491788fc310ac926471180fa2082206d093009a26d48ec84510da6065420646d381020dc44888a2102a1173611c82ba81471b4c0408371009a028c2c587110cf24a2441185690b991c46369808106e20134051873b0d3e424c388891102a2034419d922f136a318c4114711832a159c8ec8451081b34ec7eb840c8da7028c12cc4f304b11736236824902a914a60f781af1ecd128e096835a828f051c30940a38b16013429480a286f711540184259809a128a051c73b04b21a7c1bd84fb08ae4a247098fe50dda028c99d86cd025e08e4079437b8e7609641b8905301021a7c27d867925121bb41bd8581267216a4319869308aa113c9bf803119c203d474d437b8b161a7c39d825909f60dc4829833b0c1212cc67285cd0382073c369873b0d4e1ff43b0861d06f51b4e11d87f886f70dec5688ac515ba2bf47e089da8b9b0aec71f822886fb073c0ee8aa522110dee44982d684b3128c39d869f06760dec84284b50fc2115c3698ce510b63fa4376812f2102040c8a4934925fa08f448b848725ee09642e6437b8e761a9c403878f100a1f642c5861d0c4203244948c03043a22044428a97031a3ab41e385590aaa0dec1be87108ff31cfc81442c58c660b14271881c8f2f444c0994747931203ac4e044a38b1618743108943043a395c545413386ca128c33681328da719e425a87e108ae339442d8fe9025e1b2448b86d3201d1cee026819e8df746fc37d45298bfa0af226bc08110560dac5039230833f254c0cf44098b021d1a1e6c0a708a216f4155c451091211920cfc19f0cf20f3473a819f0cf20f3404086a70ffa1f7c204819303320aac20a906307be42bc1e28235038202a42ce90b508a215bc2448612855710240cc8193079a499c4da924f09063bf4155840d846a42ba204c19f0cf2) (ReplayFast.packedGroup 6 0x68641d81a08fd70dc4133826100f629423ebc1c106cd1ea60e085c9852a3afa2c8c57d173e2ba21b7d1d91a2a144a00dc3710036058c48880d106dd006e2c8801b06de03d453984fa86df0dbc2bd87f52132075c2e6803086df107c5bd401b8b22006c1b8808102a605ac84c85910af61fd433b86bb237a1d7453986ed06de007c81380df1a11164684c867706e202047af8e65159242d411a8d3a80370204017802d0036107c8cc90ef11fd126644e849887270e4c5c78c4b0c3e2abc30e91bd18810e4e2e48393178e16445ac8375009a1ea458447b586e201d49528dee8f5b1eb40718f2f0ebe1d8478b8789123e3de23d6c08106e224440a98181111d16462c883730b9201345848393178e1ea662587a90c3a08bc6208f790ef21ddc749878903be2e7479745918b22313c3d690e10d6a17249bf8c4b134e1874620857b0fea01cc79191188f5b16446278697189617244d3863906e218743d48c410c1e183411c86770fea3d7c8ec9267083e33140188ee71ca619ca3d4c5c9189618748dd8c408b231eb41c98bc70f523ca464d87610f1216423d4c7a907262f1c3da8aaf052a312a3dac7a90c7b070431e47a987262f1c1bc83c10bae1e240e087771ef208bc12782bb155d16461c98bc71e7e092c557837123fa3cfc0c0828d02c60f1408e87a887270e4c6258591171e17244d3861d188215ec3fa8fc504761cfc75943938b222e3c2e48393072e1ed4620823b1aa11a868e688b08b231a8462783a30b211a862e485910fae2d6434383810d42303462583f90af630e43f58bf109364d0c3f68c268d4316442e4886b184e1af422b91d90d821a84535486b8fae2d641c0859110d630e492a88130eee1f148d5935d130d21ae1fc85908fef037416847f1922649523f6c4b311ed17262e48c4a8faf0e6c2c847b58c3a312a3d6c04d16111e764d58fc505161fb231bcf870c6d0a261448e3f241d07fe5808081115e3e64406800d06e60a2c0ff85ff21aa02940c090ce83ff3c2c69d923681c319b433780e083c3136491741b783fe06dc0f047838c3e26ea2f6c5ed160514f656d89d9031a2bea210c4d308550fae34091391a350fa6587804d0c3a2c121efcb5d033e2d421cdc39b068e10821cdcb3307be0cb484c8b330d3a19dc00c802f037e13841cd43df86724264683439b80623c8c8d44391a06605321a3c32d21120e6a19cc8cb065e1e74696812d0f060cb41af82c7259e1eb446589a5047e09041c8832f077a0ce41f583e90d6a04ec34e846908d629ac81290070c121ed219cc783065a0d7c163804d134a09041c8869d068e085c63d83df0a7a307419c86728f3b1e7412e47b59c4e38bc6db8e1f0fe2381a3c1c9a51a5a4adc3c186b50c220cb4163839123d61fda3c1c9a506be183c196823f1a5a0e441f683eb017e0ab45e6835f065a0e441f5833d05e20d1c863821718fa31e463b8c7518f6191c13bc27708fe3d2435f87828bc7066405443478d3a254a19cd17900fa0f4c23542e98d2a327a0cec19d068e3b5c7d7400980120ce40268ae70bd62fd412f82bd1f8e07046858b2e80130ce45fa804d15ce1ed45b882b5135e1ed45b8833900122fdc02685e317362b9c0068bf51276423417491c317a61c4c35380e310d6201a174ca7d06722fd40048bf7001a013457387b516e2178c5cd882917de1a0435187fd100e1ddc3c7893506e624e47e1811d05d2060412983c685d30ce40048bf7009a2b9c5fa87b516e20ad43408ecb01c61f5c59786971276053c0a686b700ee1b7436d84930c760ba249cc24f14f924d690d87008faf1ed45b88339009a178c5cd8ae717ea1a0c78983750efe1a8c95080e30ffa201c0c087770f1e244480b8a7c8f6b00245fb800d06722fd449d83650f6a3a543138b2f0af624343cb84cf082a2f6c88a8bd28c4f0d941d38f6b1eca04b431347b580122fdc19c804d15ce2fd40e08f13165e0d947b281af1ed604b4163800d12760794374c6771949178e0048bf7093f00341d1c6770dca3962004c33917ea00245cd80f7093e0e8c15e449f80122e6c07b8ae706722fd479a87fd0ec2127c0e08f2916e219dc9838be50ffa1d847948b7106722fd42bd879717b632b41e6449f86722fd40048b9b1e6a1ff43dc857b01ee2b9c26785ab17a6105426880eb1405002649d85e300120dcc1bf8379165e2dc4163836506aa2284096849f0c4f24c41208fc9220e40ea24fc37306f22dc41b2837f165e0b1c1aa81af1276079433b857b223100262f1849f0a9e0ef419c8bf51e6a201c3c7867f0d7a24e449d8935076a203c3da83c10c4609bc23f851d030205740588f71116201341178ae727020d940048bdb195e1f5a2f1c33917ea0af402683a2893f0ce41de86bd0dda2f945fa8f35100e1e3c3fd8e4b0ffa1d84313804d15ce127c37482d705ba3ca432d82b101c62dc41b285e324422f6a374c3bd06722fd479a88070f1e1af40e08fcd16e24e0479f822f048e0aec53e449f965e0dfc24f462786720ef435e86ed17ca2fd415e83a30cf640dc501934d16e116166218672893f0ce45fa8eb51d9a188c28e8521273e2f6a19cc4f517a6189c5f28a03226a2e6c0c6833917ee161424f8055064e125462a91d908ae2f6a313c49f24ca0c9a2c2c49f064e0ce45fb8585165e0dfc313458586e616145b8849f17d2)) (q (ReplayFast.packedGroup 6 0x19dc31980fd00b21a4c11e43c786660e8c0cf4333806e2c3c568819f06660f1c1bc83f915b90f1e5878333033e00dc1e38ad102c619dc45d85ad158a097c6b88f350c461ff440388b1200e49743bb878f045e2ccc1a1811d17aa2b748fe8181173e24344988101227516b6587819f006e2b4475e8e4f0ffa188c3bb86a0878f04cc0cf816326d6077c4f8841506ce2c1c8618703073d00de0cf8365078e00dc7f043c786ca067c33b8b0f06661aec2bd816315de04cc57a88bb1d7a1ff43dc87c5073e0e3420a80e3121a01042b483651956053c08e812d02523ee43c0863708920aac99a4333833e15ec0998af502c62bbc57e85571d7904ce990833308ae067c2bd904d0cee22ec0998427083e12ec7f182c30ea61a642bf867320b21fda199c19f0d8215ec82682851176193456e83c7158a16b419986391a7516b6326819f0d82188c8cb85ac8c9b0fe40cf43c7833e15ec826822f0d82188c7068e97161e444c568419f9602067c57e83c70012058c57784170d4e1ff43dc8fdd073d0f1e580825f0145067e0cf816315de2c045838d1b0ffa20143dc87d9078e038c26886f907190f1e33e8b0101462c1c68d87fd0f8a1ee43108a35078e48ac58743c786e2058c3268415073e12ec1e3467d96022c1c68d87fd0f8a1ee40b1854f0d3e19f43768621146a0dc43268415073e12ec58f86610d7519360b1864d15dd19f60b18aef160e346c3fe87c50f724c841cf84150c42193451a419f960233b40b186a70ffa1ee42c0867d082a0e7c25d8927033d19f60b18aef16021a9c40287d90ffa1ee40048e89082e12a489b839e8c9b07fc04090b715e9155e25583cc833f23ac587416382c600dc94485570681058e2ab8b0111762c3c2798afd0c9a0dac0cf833904be3cd42c687fb100a2bd472587d90eb643f47fb8621092a188c0c08a3510423cf40b1937f12220344913464d89e6155c580869f0dda4a244a1458d896a04bc48a8ce50d91155e2798afd08460f4445d86a70ff6392c2ab8b0f0b1a2bd425a8ffc8b1b108c1e886a70ff6392c3fe87c50852133c00d858d0eb6148487e84a9092a203c31184db06e6185407a8929035e341a2abc8bb084610a4267801b0cf200dc702925d096644cc34a8556808312947694037806e01043fe85a98d4e392412f8ac480832bbc9908af509561b8c57e86b70d6a22ec3dc87c5073e07fc20a8a350c422c042bd8f93121a17ac65e807d008247742d4925d173d16a67b282c704821ba2020d32115ea1b8c57e8aef09561f143dc839f082a1b940ff8add146a18845808f930bd61a9c40287d926961adc65e807d071a2b140c88ad100821cfc45886cf20f1010603b86e50dc601043078639094e119201bc6950dc22c342d48ced006e2c022d4c6e1161a1b8c57e86e515ba276c0c686a7100a1f642aa851d0ab2125445d90d706e616a47db84b319ca34dc4108d39021a2d822d4c37315ba22ec562837512522b421a0c943160108f61a0881d09de3e7a050cfef025e115c23491d9014201f43648103047a41320c4c61d0c3e032c0c4804d14610f1e822836f109e3fa20ffc4ab23d106260268189019618745768b051d7a1ff43e287b90cfe22bc1b8808103fe2bcc1b790b70c4610543838c4d099107fe76d84ab23c50626065861d0c3e01345188aed03122c9c2d4892f158236a45798e491db612ac3fe80e30f9d062630e80cb009a2bb430f8a310312038c04083c715e63b6c341868115822bfc941861d0196013457681890c3e28c404083c715e612ac1b880e31fe2269c0ff8af919aa15643268cbc878f04bc98941898c3a032c02688af0c3e28c41b880811222054c0c0816b0312135c56c41898c3e18740268a3106e22b3c4578cd71582097c3538805100e1f643c783c70ca2156457c86d9171a07fa065c61d135e0624065867d0fa106264d7861d114a1f440c480e31296287472b8c0892974c6475e81c10ffa24863bb88aa914b26bc11d861d1242302433f82bb114a18744a589af04761cfc1b1808105763ef40a949219cae1c4c50e80e3125e3af450787fd09561f3e3dc87c51242132233ecb2700fe070468589e51cae2cd2065c18901c6032a0c4c81f0f9e425a065c9af01020dc415a861d02a6047406581c105ae342c4178769045e201c353928f0311032e488818105a60dc48cd88ab078a1de43bb828d0ffe1e241e386a5134e19f406549af8c3a187c10e8e57150d22ae1b8808111560aea3e8c9ed1cae2dda2e0c6810fa217024d4c25f1e6a201c3c78cf91ae1269e56c8ba11cae27e22f6d1b30bd9269603d826292a749b46a6493b86f235c249ccbff1272006c54249398c3e300249acd3b05cb14d4265828b05c90f6e37283da85d3416c174491f812609fc7a54913892602a247bc61d00111ef61598e731d3d033e06781e08d971b843458d331f1e1b6a020c2411f9a15ec84c867706ca01cc30980411d66268401891911f961b2c8e780b6808324c402087bc919719d437090368d131a241bf86251fcd0dbe04090b7025e115c48b937f0c2e19b433786610cce08d442d836f204a099a455c153045e330224cc1310476126244ec2b50d4e425c5b989a8911f0134576486b9e5e1d7c78b82b506e20aec1e2822f051a0d14455811d0302058a3fac3750f591fb688e91e5006104be09784c310b5) (ReplayFast.packedGroup 6 0x113e42e823b09e61a54259867900fe1cfc0d98edf20c640a21bdcf4504cd0c56110831c859326d493383c509064c4200fc82b0cde0b24165801f04ad096e2cd8d4084af03cc30c80690062107493340f380d60dea00fc0fb003e20ac163801506e201ec2278eeb0f6a388483e401f89e620ac16582c9058e19bc1b884b301e641b401881172046100c3098619046a4a243da8fb1003e095c12d897508ee22dc1f28315044511de5b591d3016d096e16582c71ff2474c72840f3905619bc16482cb01e60dc425984db02a6408c12d861881e720ac16582c90966019c01880f302ee474c20184da81e720ac16482cb09e60b1c33783711ca24a2437d84f501e6143c2a1861904b611dc0aa81990dd920ae475882b11861bfc2c484b309b6012447bc4b309b613cc1b880812392244478e8ff51e064cc4919846891d720ac46184f30d3a0dc4259867920da23ac3a48911078a3fd499848eb91861bfc25984db06e241b402191f11c4203fc30883710f6a3ec4227482ba6ce1bfc2bd84f5105623ac086832d054e40143048c9691d70cb45de821304ba352a415c6ff0b0e0dc441582a720e64422415c8c30d3a0dc4259867920da1d24415804309b5230e37f869d01ea230c27982a70b0e16241b880fb11b3414c01848c386e212cc33c907301f61d2245fcd190df1168633b8cc50b42446245dce1b1c460efc6f847ff9186480a3e8c7ff099918ee8f59004855b1b94156900285d31f4434a88d905d218ec1ea48b782e2244a45acf8b06ad22960498f4690f310ac0218266909f1354825483391ee0af240ec04d0b7109fe13f8e08901f20ec78147ff9e5205023fbc61d17551f5e30f8a748fa3025404d863905d11f3e096873f206e1b2483c90910c291d4e3038cfa8677013419d47038ea61c0c4f647a98cae1e9e12f86a28f071a0c390475393de006c30f89be8e433a4c3ff8d2f0fae1a8a381c61d13dd1be6004861d0c3e0af400d89c28dd31ea47e3438187024402177c57b05de38aa350ccf319f91a4e9b48e9e8cfb1a0c890466986e22692210c4070841193606e8e348c7b12cc5c9416f82de2ec231ac58914c50eee05283ba8bdf465c3cb45dda5a647ba010c02b004116e601b8b0c8b5b18d42ee44418d3211021b0c69306c1027e343809e8777029c1dd452b8d063afc1bf81c10b5907ae2d482bd03d62ccc84c857b058e19dc34e914f173e14ac4868427130107ae0f585838c0e3c6419886910cee15ec84c8a731f8e3e4c0c88ccd052e391c2028ba483d707ac2dc825f0012006c1fc863d105207042c191c70bdd18f600485ef0b06097c004863d1276187c532463d8012188c31288b110662e6231bc25f0d4d17de0e080e3001d16e600485b18c3e006c53f41eb80120e6c37685b904be3f542f785b1038220a40f587fb1c96187c5408a65238a29ea2f7c61f14a516e61cd86ed00123f544a045b1a38e160a2d6c3670e0116a615e80090036169e30f8a3e8a6b097c79a42bd8b4e2e5c2d682bd165616a429a8b6c8b532c4433f82bd1656097c35187fd0eee169c5cb80f715c6471c2d48c94857b169c5cb82f1057a16b689a8bea8b53038c0e088ab064d169e2d68be10b4e2c4459585a90012013457185b90c3e16c453c45b98a3a40fc5eb45b1a1fe18f48b945ad8b4e0af45f585a90012187c53c8363196916a65b68b1106f20c9c3d6804d15c5169e0268ae316220c9c2d3855316d9169e49681e88aa70de43d6453580120b1c29a8b1104be19fc35187fb1c960dcc1da87e90c462f9c30f85b914f114d67e2832683ff1ee43e281fe8a630d8c4d544cd95fa14c400d84cc8a63187457c44cd899a28ba1edc331199903f6319869307b603f2266c61f15f9132e35b8a5c873f1a5433c85cf16c10b962b38e0e828305045c2861f003629620a0cb830c3a2e12047cc5106f22f2202cc6e30a6a0164047839f24ae2b84845869705ca1e9c9b685350dc6132c0a0853121521ae42f7408f8a6a023a265c5350906122449b41418dc6132c3348971028221e2265c39f2196495a263c9d1146e03ac546448f9a5613321cfc39f0d2e47d4845863912690e7e7cc819b02de0e7c8458535099627ac145848f098e0ec2265c4cb0cd225c409e86e310f2132a1e3c5f30bee00221cfc53520d614d4869808e871b3e548644377857e334211ed2af13ae08f44ed4333a16e12d480a813f10b50a3e19c873a847b006c3c141d793aa27cc5058ea313c1064690385a682c71a147f3412194c22adc1bc8a70823316c445f40f98cee4cca077c6bb0cca0d52020c04d158900ee7058110806f22d445c816315de04cc57a84ab006e2b441e38add00822bf42d487fd100a201c3dc87c50e661f643c7839f071a03e40c8819f0076147c281846f0aa500ee090811f00761c5c390872701de063466b90df0231067e0c788b70ab106460cf813302c60f1c2d487fd0f720e7c20a890d07a200dc56e8ad106ee231c14781df146903e60cf813302c60f1c2d487fd0f720e7c20a890d0f8a1ddc3ff803715ba15ec1998ad115ea19dc57788bb01f24d4c7dc82b1158a11246508b3303ae0942020c333219a00dc1e38add033e15ec568816315de04cc57a84ab0cee22ec76d86a50ffa3d7c3dc87c506e20e7c20a890d0082094436c8449158a064428140f98f8e1de407c40fd8dca))) (q (q (ReplayFast.packedGroup 6 0x243a0fcc00511921a0c48c805f00c617e435187fd0eee1f140aa849912163ee40568908837b01340aa416b809a217a0aac89908f623a20a1cfb912a904fe02688a2826f0134460412b80be018447d9013123103860e0882e800b00141f24083927e114a002c3f309ee020c465812b009a050c070813f000a2354266884b026e13d449c413780be018c7dc888322ed001600280e1028601340958137027f257c46888a712ee211c73780eb09ea251209ec2950d1104de048813d026d02460488862827b0dfc02f80631ffe3ccc92a413b81d639ba095c67501060b1c09d813d0c2204ac1a883310c7504ee031805d0f6a04f4041812b06a204fc11f80e1000a0d9433a806302761aec26583311c4a37cc1df8e1c8257017c031812b027e020c1b2815302aa19d404182c70d22436c09e824100b601f40184155827e020c0968536827f0554198805f00c601746f3813f1b690556041813d04820b1c348867500b6017c02e90db0c22473c018803f0662361c1a8863a827b020c0a1804d06620b1c1b2835b0b8e018c02e80611c2a3694909813f027638640308dc900c6385402e8da508be04f426684f51096052e0758938828717bc041412b8662379a048c61f11bd020e041800500be0134070809110ca217c0a192be81c300140954091800a0244041800502961e2407088fb052a446c41c414b80be01843bb861f202623ea070c37901c1050e43b8867031a20c2070c05f00c20d0c3bb878923fa0f040c680e0827b2e2c70b40838106001409bc88d0c3e26da070c831107a0a5442b40af9f0216cc0fc409190ee187c4c14083810602440578d330c1e017c0308cd8815f024404180050dc219d405780e10a22018402f8de102e6182c71d883f1bae377c1df812b90ce187c48c40e18106001404886d7015e05cc370867500b618542c486bb00fa040c0a584e701c102be871868b0cea017c02e82810c22183c288817d1dca38dc03b8d831b2213bc67f85651b150246041868b000a19d4048860f1a6614449128ee48123020c05786e10d7a001433a8089010e017403080910a1e05dc0fd81371ff2409c6848d7d01a21aec305857b18fe04f46d68d93104e1cac3e686310c3e187443d409180ba0184669873d02ea0ec41988da481071b84002867501060244095800500be018c0308de3050616f4031805f00c2378c002812b1d1606f40dd82811bba18cc6f384530cea017c0318a3b0d6237ac2da8dec8257001404186e1009a19d402f806300c214440958de31bd2483430681af1c7620fc6ed8dd91bca0efc43388990392243c3038c908257001404180af8dc219d4048c1430d75020e345867500c601740308da71b1a020c669851103f61834807408380ba018c0308da71b1a1ed47e54005815e018c048805d010204ac20c8d8d026e121c0308da706e21e5400d846924ce48e46dc81551b7e0a14535868d0b5e018c02e8d7f0cea020c04484f5000a368c2ed8d1d207a38e20aac3710102018c02e809108321e540308da7247236e4131801b090e36ec35f85ce815f04ac20c8081012236340528e510036499c27a8e0a81231144040809102e6016c15d90af1fae049c22a910881231a3c24384190256183c699867501223fcc0aa9027015e28f20aac4871a661064095808100be018c02e8d8f1b22362435f84f5123a240c4bb895b06ea3ee447387cb0efa361c23d832b1181024624384190c1e34cc040837100b6017c02e937f00e648e40488d8f1b22054c6c486bf01c6004c1b7409186e201cc9bf80910102016c0b5812702aa00c40238138890f121c0bb81710355121e09580810f2a1534246848708d11ed61988db48833020420c805b04764e0c5e781728833016c9bd823b02e604a47eb412b89ea04aa1b7c90308322302095c04d01021ed4095837100b6018c02e806108ae42dc1b784691b4e42ec36947b588ae3632131c919136e0de447d41d586e209941318db120660b9c0ea479da01208ec167835907560dda3c8c04d1131173e30e899a8b9b4d4c448444f90f6187c4c943e387c6217a220c8650c3e23ea20cc87f08f50fce89a83e587ca265c30e89b087cb006c444861f13610f8e30f88b8873f06347fb437d86fa118446691f086fb08ec4348e4d2122185a1bdc3710fd632ac37d42a385821e7212bc46508da01f407942398c3a16e211ac67909f502b611a80ad06e2106211ac239015a3ea426c84f30273020447f89b4815b13d411a813f01ea03ec033815f06e219e435d86c909e61bb405683e306f6095a056c23501ea019c07d86c90cf20dc435d813f003e198c0af84b30dda04e4131861901fe0fcc15180ad1b9e1a640d984408273057c33c83710d761bb411a8139003e3c9c3c842359b9a08e41538239122212cc672808109ea019c1b8837b0062037400d8371215e42041f2801f046a4d9c8be423989ea13cc0af83710cf23d5a0afc37109e621741be815f010236c20afc39f06e213cc42e90530cf2007c22784770d2a12cc07d80f5027e23640af823901fd0e7e1b884f310ba414c33c801f089e11dc34a84b313fe0e7c07a88d902be17321cfc4f30d2a01348a280b716d640d469b839f0dbd0df61b884f310ba414c33c801f089e11dc34a84b3078a339404081b306fa00c426c815301ba23dc68444839b3a10da23bc04d0b9d) (ReplayFast.packedGroup 6 0x38c32c865b118a098c12f83690b3a1054199850911e1003e0a1800505a603bc3b0805d00c2003c0e08d2f00b6109421185291caa0d0c230825f1b56087c6d2405b81de1d8400781c105ba038c6e682d70cb6016c0a184db202a12e45cf80da807f11441558612801f03bc0a18761001e10944868ec1007e115c06dc7c500be018c06d403f8ec2109476087c500be018c235803f202a036e09f86210a1221c2007c05b0ec203bc0c58679001e00bc01684b708aa161c20e841309d2296a007c05b01de00140a1877708f61f143ef805f00c6017406d86590cb60acc0b9824119c207ec007912d0686105412f8135041631fc16a859d1b36360443d89610c1e0d4430f850b1b3e09dc6cc420b80b605cc120912d00be018c18584611b860b546ed41fb80b605cc1208aaa82e70acc32c805b04160e041b7817301a21b2401884cf03f60d0a1c0c05b00be018c0308de30c320344364436f80b61184486834303f62aaa1a1c36f0009082e1598659000a016c007820b0686118489681fb06df028c46b434380c601846fe82d51b95082e02e80611b2a0b5463f41fb800a097c02d802b0b2a1624105878103e2114c31185c081b7050c077876100b60b64071800f01b6338431a80050146113a06dc0ef0ec2020c00282d901c6003c02d8679077a1a7c02f806309b607ec120803101b611841a1830b0676097c4b586091bd90d0e02f8063025a379a06dc05b048200c402f805d01b604b46c340db80b6090401887610106001416c80e3031619e41de869f06161ca46c6861101b60cea185c05b050b0904096803083f703bc3b0808305b2038c26d805b031619e41de805d00c207ec6d2817306ca04b43e789a106161d220fdc05b00be018c03084611bc6186409686c8831719c415882d901c637347968eb28287020c403878f0ec2016c11d873f106a020c0e082dd05ae038c1588fc506e60f0c0c08910827f017c031850912c103be3bb80ef028604fc477892f031646f44a4413f88f604fa0c5c14301de201c3c78945027e1f143b0805f00c607ec0e08cbb05ad050e07788070f1e1f14002805f00c601740308fb902860a140998961009a06f411d80a304be02048578dab04423692099c1c103160134099418b925e115c3bb87610fbe001416982d706d2028c32c926704be062a142c06300be1f147dc816b12c207ec026815483f7001404182d3037a21d4051416b8eee0014031805d08ae24bc0268369014602041e2825f1b7a08846da4133800a22b430e81328287006c077412b8c3e074c0f2806300be1f147dc857b00b625b422b911d235e443a07ec86f0c3e2552048c44f0122113c310816b00c6017c3e28fb910e21ddc23d85ef10c903be3e2877700be018c02681fb0c3e255430f87c500be018c7dc80ef264225b2077c9b700c6017c3e28fb90eee020c1de896d0bde04aa048c62110dd020e07e800501de020c04889930e7614d44db805b1209024607e809101de00144b686a7009a22e4002805f00c6097c1b383d111be0704697875f0f86108c0a140fd800a03bc352800501061a0c33f868108a603f40fc804d250623020fcc04d112103f6002868108a619fc341808301fa07e447388c5072e18cc1c541f981fa020c002868108a619fc19c9283120503f602f806108f61dec3e480fd105e07040fc861d000a19fc32a80910106017c031899b12c241ac28e850a83f30014340828481fb11ec3bd87c9000a1a0c32a809101c3017c031850911a1024600281f90122237c34180ef0d49024600280ef01fa0014048808303f21cec077805b09761a6407088290af20794701857e81c3038400240fd9912114a048c005010607e439d804d0d3e024445685b91122225407e88c10dca3f5430f885e81fb0d0c3be88190702188c3604091800a020c0fc873b01de0244070ce4911ad02460fc800501061cec07780e10dca3f54048868301fa23ec23d87210ef103f60778083000a1a8c2f980fd08a50cae30f886281c30014070845316b60f1c35140e1800a3af402f80611336240c070882883f3001431b80ef81061ff43bb80ef03f20caa1b4c50d115906f63e2877700be018c0aa836908f606f21b4c7c50eee23bc23d81548657001434f8993051e23ec23d881c83f301340fc87fd0f721d841cd835f1172237c74f80e31a5e0704486800f082a39044aa88490f2e25b2142c82908a507e647d804d0ffa1ddc23d8037000906f67dc88f082ab017c03181bc81df1ff43bb8083000a055439d81f9050a006c372804d06d222b423d88f5072e08ec07742858ffa07e4002873b0ff6392c3bb805b050a235c4cd8683068623d411d832b06e6020430d432b8d861fa4195434380be01847dd432b8c46496c2294285803607e2131c5dd11dd07e602f80050e761ff43e2877700c6187c43d88630af607e402684cf03f7217c437847b1f7221942f7887083f31ff43e2876100be018c0e081f910e207ec37286eb111a3ffc43b41fb91b634bc42f41f98af61b0482682850bde411a0dec8a31f72229a0aac0830c3a1ff41cd8777009a22b423d833911e9020e48c81fb03f2246400282630ff6392c0aa891d037a2dd41b98d710fd2020a0dec2630ffa1ddc0de415584c61ff43bb81f9009a2c9c0aa4263800a18dc0fcc791123207e40fdc61f10cd07e616981f90036)) (q (ReplayFast.packedGroup 6 0x1e3c16b870313ce273c80b89fa83c719dc8d3419b9946066c57090990db2024c29c86e3213236741c6419b809a18dc3fe87c50ec22b843718059071e060c4fe86d91e5e024c04a819b094a01dc07190c903c6053428e818908920474283816a890f04ac0b5447b809a4782229c61f15050db674b901706da49aa1f6c61f00110e8678f83c70bfe302a1cbcb3905d3187c52042ad8ec21ee42648c811a5d01b66fd806d1b2e36ba0ccc61f1379015e02b86e5074249fa02bc6e506d61aec32f8057072e322c23d83ed03320ba202bc05721460ba40cc807708a60ab223dc6dd09261b6a229c36b0cba3eba227ce8110f10f7e30f83de85d73bbc175417b9e9e05ec82440578a86015a1f6c36b11c60fb48418f4e80af1b9402b407f9a0601fa220c6372345106665386d508fe0dfc159878f0ed21c141e083c31a5e39f4058815d06d1104e1f8935b00362e821f9c36513410fc65d1861f14cd0fbe80b8d2e87cb24e4266814101d64bd21c7c9431462187c01b4277871e0fc413b4005800a3dd21f1c0050ba90f760028738876300147b84395800a3bc21c5c0050bb10e060028c9c8167001405941f7800a07da1b7c0051de50da60028990868b00144364343800a1282199c00521b90cae00290548617001437a4011800a0042173c0050ddd0b56002871c856f001438c42ab800a1c5a13bc0050e35098e00286f2849b00143f74239800a3b8a112c01f09f5082e535848908ba4e120fdd25b072507e69c68bca837b29a48ad8a9083171af40c5417782ea05dc669419f89ee067c5a280af009a284c57a818b183e1b843458c19037a2ebc73b884517f61d8474f85f71a5d06f60c58c1f07ba02ba0cfc0af0316398460f418b8c3a02bc0268af5028613d45fd84170316284c8b2915f03920ad454b8b2716fd062e30e804d15ea2d14159814309ea2fec20b915f1425050e0a1800882e7342c57a416b952e188460f41438286006c00680ae82bf024c04a8f0a82ab22ac3ba86f68287187c53b413f8c3a2a4a09bc61f153104d630f8a4282673ca47898b14825f1874095c61f152503f6026861d15e503be6a78bed0eb102be5ef80fd176603bc05781c101b6308c3108a9b022b0a9c1e240af815e30bc07e8bb3009a2bdc6858b4704be1a9c3fe87611e520ce45c040fd81fa308c00d8c2d0c3e2a6a07ec0af185e17f40268af70c422a6c4bc80a3113a07a45c040ef815e30bc0268a1515ee395c5fe40e181221cc2057ca1518520014347804d15ee25cc8a084f71766306c0c684f517fa03ac048872f0f121f5408a911b1d5a067c7e78eb902ce09b424b852e812303ac733406d9bf601b41268e0081131ad435c83ef1ec1021e98582e71ed9020e15b82d680ff347c6b585bb1af501be1ca81290e45018695880611435018e22b8333025e12d4709841d22922c7c77f87ed03764132030c01b1a41017e07188aa80bb07fc62a87d51fdd003e84080812461001e06881e0800b001400787fd0c6e003c3fe80051c920174003805f11ae46f4195405f8146001202ec8df001e1ff47248004800f001c02e88fb000a001c02e88c5001e1ff434186a30bd6240c2fc85f311ea114c4f885be80bb003c3fe876d000a020c02e868324d61a8c0f885eb00be04dc0268d85117217cc229405f80c20014041805d00be20bc0e0800f0ffa1a0c35185eb1d6e0a343b6926b03e20ef434f822480bb003c3fe80050d4e0134448806100be20bc0e083670685001e00787fd000a017479a800700be018404180050cfe1c5400787891e7e192446f400780be018404180050cfe1c5400787fd0eda001c044808724d63adc0578f3480bb003c3fe80050106231479a8813194e1e248ce864911f5003e0268091001e001402e81c100de018c03f8b270a6a0b1c415895a80ff0244031800f000a020c1de849901c21a92031c7770106017c031807f0b9a225203fc063001e1ddc002847b1c922312031c05d038201bc048800f0eee001429a806308f6240c0af88ee80c7007c451405d801e001402e876100c601fc07780ad012103be4518d2f119d03863e280050caa1a0c070407f8122003c3b08005164e14d43d38e431181017602e87770ec2020c02f80ee80c7024403780fd00fe018c02f87c51f7213140488761037a05545938d2f11a1017602e87a680ff01fc037809101fb006c099407f80c6017c3e28fb9098a003c3b0800502aa25dc697853511a101be031805f0f8a3ee42628091001e020c1de800501fa05ac03f81bd12ee14d4037407f81fa1314048807f02d606f207ec00f02e502460078005027e01340c58135012203f40958142831700140e0818b06ce003c353418b827e02420b9c00502870d9c353413f809a04fc0078777000a050c0b9885f110a21ec23d85f91a36219435184530d061604795886282e7187c45c81c91325050e09f81350c3e18844c9413f801e1d84002857b099e070402681350c3e391445c4135801e1d84002885f1a5e0b5c3d4886281df03bc9a9847b03f103be44a8d2f118901763bb876100be018432b834505ae2252007c04d00ba003c1f1405d815a03ba02dc69f0471003e3bb847b001e110400782d301de1ddc02d81c100ba0da406dc42312190176007877708f6187447d405b8eee11ec00282d3098a1f143b087df00be018c16e82d71a5e) (q (ReplayFast.packedGroup 6 0x8b4113825d0412085433b845d0cea0974330805d0bb6184a10ac00900de19dc33c84eb017a02247058f1a83d7316c2cc8c66832f176c378802f086d05d60938c7118b205d42ad8c6f02c2057433b867518e218242d7800f18b601bc6308c5d0e160e54629847908be31aa0bfcc7102c3086463141278cea19e4972405d8cea19e427d855b02c1003e330865f18c6003c024929f043e08442f281ea801f318c004821f024e318c10f8c7109d6002463186770d721ad433a86790cf6346427d856700ba003c043412798e202f6634843b18cd02ae21f8c6c80df01bc10a8c6280df0af4330865f060602f43d9806f05ea31c2037c6750cf213ec15e80bd054a025c33085eb236e253432f85e5054e1ad40cb853b0ada13ac03783cf043605fc33b8675117e1ae433c867b0ff2049c02e916708d6183c62d8c5d18a631646328c5f015609cc01a406f8d721ad433c867b045201bc918845f11b902f605e8f6118c505d633a8234817b02f408780a5012e0af433086650d6a19d433c820916360c9411084d502fa05d48db84fb0ada06ac95140bd857a198432f8665017a0264053827d04f60c5448f40bd857a198432f86b90cf219ec17580bd0412466c0548303886a179417ac22118c50bae15e867504120bd411a86b505d615b217ac6770cf227f4330865f05ea17a2175c2bd0412198432f866509ce138c8dc8b1a857b07ac33a86770c110aa680c933483d719dc33a825d18e1017662b893d18b1002600484f7055100261bb800910650036290805c8013003415e804d05d60aa400481eb17c62b945e88bd90df244bc07587b91d9e187c3ea8b6f14f62c9c1978bf3073e2e620aac0e302a907ae15482bd0606162c02682f105520f6c0f5889e860715e430086910cea1b8473f830324220c1c1b043038c0239fc3488303060a334c27190f0801b0af4193800d1cc20aa2193c2a910660af4193920b07b50c9e419858b057a013417882eb03d62b9215ec2a907523df441982bd0012187c00d8a64857b002419383a10c3a355c00d82bc864f0c9c004861d0b510c9e1d482a9071a0024193861f1b8e07041e3804d14510f1e75186451d7d0ea641982eb0552002430f8a7314f50e8617582a9009a1a2c370849f07422b945cc8be30df239dc27a8bd087430aa4200800c85d70bac1c6c2a90012187453982bc85d7002430f832700120e341758a810c4a2a04154858b009a181c51481eb17da3a8a1c6c38d05521d5415e868f22810e361f68a6485d70aa400686e11a6a0bac1bbc4f505510bae00483770b4e0ddc154800d0012181c37c82eb071a1f5a175c009009a0baa1c6c2b301d6353c6fc4377855229cc00642ed9e2617dc3bf42a9855220ca15fc4ab0a422492154c3ed057e0bc42bd90990b160bb40f582a90c6e1ff43b0867701da1a5c26781c105ae0ac42c242ed8552002415f804d0af628a48de82ed15d60ddc1cd8ad486ef2b2c15486370ff6392c49d91c50c464004572436d9dd21062176c0ed03be133a175c61f14510afe004861f0552162c2d486830d4a162c02685a90ffa1d8415f81c103be251a15fc7fb1c9615ec15482650b1616a4004909910522434267841f01da006c5408a7b0fd224041b983f314a50aa61548008855b133c21181e503a62a945cf42a98c3a16c415e428b980a22cc0768795180d0a1631b87fd0ec20e3c794818284cb0794171405b809a016a128c07721de05420fac2bf0c1e07d205fc2cd2735019e03e8129025a04c4033836500921c44655846b21de02fc15f823f07520bb4337896881db03b49a8407b825a019c1b287cf04820d4c175803080eb019c09686c906ca19dc2d587cf083e0a12032c23b06ca0194132937b0552077403a8e4d00d61e7203ac23b06ca019413281dd26f60aa4033825080cb0d94032807500f61e74128c12d02520dda0cdc71103dd057e2bd86770b8e09041b28f6b025a0b1c8c88ec50d2a01343139025007e02a403b90ef246104d630f8a54826704cc5458621180904ce30e88b2824b1fdc5d740ed809a03b41b8919b026603b43718fd500ae1a7c0928e5d026a182419d8c7a826b1b8c02b81251faa24aa099cb2715c201640af86d881db01640cd825105160ab4099813506da03b4097436d80b2078e026882c826b01641288453055904ce02c813481db01640f1805712ca1a8c3fe87610266162c403878f0ff61dac3bb877f01da187c52b836d14d10ab60cd82510516015c026805912ca00dc5a2816b175e2a5c7898e490b16078c0e387fd0ff6201c5bf87770ed61e3c1b6428b80b21af40a185eb0bfe0f1c2fe8c1f184a078c2df4251809a434c1c682510bfe17cc5968a0115ca34a41d042518d3e066c02b833b009a0ab4128806900ca321c83a806d10c109460cd838d0d4e1ff43dc847b009a0ab4424841521a636a402b8edb01c620347cc828b0dc6367429c8695219234ec0c48fcd0af624342e9845f04a10ab635387fd0f7211ec2558ea1071a187c255819b043a26f42bd82ac88f70e347cc83730336434c02b8413220a3f6c35187fd0ff611ec30f87610ed629044e28e9f022619f21c6cf9906e6066c8698057009a433401b838d08262ce460582b3078e3b2c5048d771fb50e360268037219a0e340f18caf04390e3602b804d006e433435288930ffa201c3b087770122) (ReplayFast.packedGroup 6 0x3f605e8137138e03f409b89c7017a050c8c7870302aa07242eb82951425055609b89c7017a035410c89e3038217245094143817a4bfc06a8a0f13c615ec07386071f1904de00d930081cf0acc1bf813702862814073876d0f12204c5ca8e7d07820f0c36a826b0a460d1442a80c31035039e1bf87610eee34bc74f81550382039c0b583c1051a094c4e3837104c2349c11d870282d7063c0c382b30f161e1c3c6876f1c961f645ca8e7d194e26e413a830a82ab3a7c0738d2f00720704421837f0d0e0acc05e81091d560f0c29281a90f161dbc5ca8005095a45fc2c985750435050e1bf8e6f1d5a03ac3c38e4b194e022c3218bfa826f0dfc4ae8939141a45dc075875f0ec21ef47258789194e1b541e083c304ea057423f80b10701046e07e80bc81c3290c54189c702762a4206ac0bd01aa113408d40d581c2307c07080bd01aa29cc54b40e181aa046c070812f94e602f2070c00915220ef405e849b138e06f43a98a9101c22a0a08dc0d5017a2a4c3ca80af01aa2a4c08d855316f9046e4b181e881ab187c05e8c1f0c0e307c095811b077a02f478c8583001e307c4b780bd0d220b1c2bd8f931f8e3b2481280df01aa4302095c4f70179046e05e86bd01fb187c0cf40db856a08e205ec0db017a05ac02680bd15ea0a945d7813712de03f431b81e90ffa2dfc3b082b505ae07040aa40fd826e02f406d80a3183d02f630e80fd01b601341528bab15e602f408d8b7d02aa04ba08dc0af00ca04aa05ec0db009a2bcc4b182a517560b5409b8f350ff6201c725812f017a2df40f482a2817b0de405e8c9881fb036c02682a5026e070407e85f90bfe2eac08d814281fb070407e813701b63c4c30e8963168218dc3fe87611e522df40f4812a81fb036c07e411b826e19fc12f85f916822bcc1bf811b1a5d036e152801b01b608545d740db801e04dc2bd82652132006c026817303c62d1457a8a97054e036c48680ed198a02bc4768b7f0c6a4462153c13702e6078c5a286370ffa1d840268af50af6099484c81c105ba038c1538bfb01d6284a153c1d319c240320f1c00f02e604dc2bd82652132006c0f182a70382074c15e80ed19c2187c52186370d2e1ff47f68672857b0a9c0e981c102e6078c057861f001e04dc2bd82652132006c521825f238e295c1639118854f04dc2bd82652132006c1b3882901b6243420f80ed015e11043fd8e4b0c3e2a5464191c506e60fcc52b41e38036078a0b9c1370036013415380af028603b406d81c102e617fc30f8f13145905ce09b80db038205ca153c2f1026e15ec132804d054a0dfc1538af50f061de43c588150786329c0c086231162401c11791ab16fe0d9468581c1121a01d42308150854f04dc00d804d054e14ac41642a7826e0dfc641801b009a0a545168a950f0620a440a81c1194e192478942a386e22d041528bab00ca02bc1518ee908322bca152c057015e0a9415382bd16fa0bb460f804d15e604dc0ce81371e6a32548e387fd01c6070449042ed854a0af4243429f8b5a0dac1048e5b19260c8c8918e8f029e0e6414f42bd8c420af430e8a96857b0af409b873b054a013400f84d6857b04dc39d825f054e013402b80af115223cc31091c710e6070483742a7857a0a9c11d90ae857b0a9409b828f090d0a9615e82a485d7093c8d542bd857a0b5409b8057015e3cd440187a50ffa1d841fc839b0eba187c5488a431a5e00240e0849b121a105422342d5833a04da15ec13707362d140bf813700ae0e6c5a280af1e6a0bb43fe8bfb0ec245dc50942a5809a2bd43ae882c85130d9416383a506aa410445041fb8c4618940fd415582aa21aa09bcc2b0c3a308400d813684fb04bc54b4273882e0022133c7fb100e392c3c78cf91d69097602689dc8473201c3c787fd0eee47f479f92e716c908d6058823884430de472785770c8a231a044c0891e69086e5078dc7142108669938a0e842b187c53441eb81221f520cec5ff001105fe4ac836682eb013456c4165809a2c120b0c0b10c5e1e143e682d50666014417c4127809a2b0208dc75f0ec2392c3c489230d8502f633f83b5192a471c38086290072091c40440ab8162057411c40898cfe17cc32786411fce3ad456c8b2316ce204c159877723421f9419f405d80ba046a037c17d07ae43e202ec0910e5d003e00480ab00ba003c03786770cea31b462e808918ce02f41138c5b0c12068c2d792ad0e161d3462987a125c611846348c6b08e20ff421840bd8cee19e40448c67001e31b4740840318d210f49544089801e31b421f8c71254e003c636843918d210fc63886770cea18242e58c7308ea16bc05580b500ba317403786790446316c275836918ae059c0ac8c6f18b2157c736405d80ba0844631405d81120584638805d0cea19dc0378c61001e31b43298c45135a19ec2f680b50d7208b462d81eb232a0724133826108c238fc6358c97061a11bc6328c5704da059411c4089811205fa055c06f18c102260378c61001e19dc33c8c6d0ca60024055843d18ce31a49718f050bb6314c0248c7318b609bc3a5405d8cc219e4076825f05124df2007c1750be217ac007806f0cee197c33a867900120974093822d044e0824101805d017a12142ed84fb01123d840ce8f8b078a079a0cec06f0cc202ec420819d0c29017633b8175024e17ac007806f0cea))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c0644083827e03b403a81c1009a1a7c00480830bfe05042dc408381ce04fc03a81c1009a018c2c5800902aa05d435387fd0ec23ca40ef818701ca0d7c72080831a162782072cd0b1625020e35387fd0ec233dc07280e910061e9449c849b088e111402983f708361e4c04182e6830f1a9c3fe876101da04dc74e8f13033105d607681c1028346d40a0416b9a162ce20aac063009a01d409f81df0d3e16e48f0806300ea074c0f28009009a039c34f85b90d4e42642bd815507f219fc26685570ee602bc28e8a0682ab018c03a81df0d3e01342dc813f01da2fe2073c07500c6077c34f813f09f604fc03a81c1009a00240aa85ff027e03b403a81c1009a05ac20980e70c3e1d1c513416b827e03b435387fd0ec2013430f816b151e274c51c9177149d05ce20a852c82d704fc35380750382018c30f87fb1c9601340b581731482289467b80eb137905ce7898ee90c0628ca0b5c67f0d3e04fc07680750382187c19d804d02e646141bf92a1235a3e9c0b541739482289474e89bc82d7387c35383bf04cd055634f85b91e1205066858989167203ac4f3413f80c602ce67d84f30c0601ce21192d3085200fc156882108aa01cc39f937903ea4cd203ac141015e018c48684150af6133c00d83670a5a0e5c09f806306ce15ec2678009121a10540a080af0a5a055440287d90ff6392c3fe87c50eee1d84026869f00ea24e479c85b912a202cc3bf40758cfe15ec17184cf121a0d9c1fc8413194e0dfc36a86231fb614744589007030208bc22e84610ada46ac84e86b701c6054474f8075159904fe03183670af6133c4868415028202bc296801b027d05560768f350c961a8a0a0c0630af6133c0768fc7209a115c00d85ef221e06ec25d800f122e171458f413f81da152a09bc6570cfe1a0c16b8ac681cf19fc3418b2880c7028c03180e7026e02b40644137826e05ac03180e7001202b454e8aa70fce20da09bc0630d3e0914073813709661a540a08ce5001e1a54259833b048a04fc30482291dba43d20a0c00f1dbe1c2209fc00f0d2a12cc7c3863d26ce3acc162413782820ee40aa8063009a0dfc0b58173056604fc667881f20ce1fec40381130ed604da0b9c4cd19aa333a0b5c4f301cd05568c68141815a039a09bc81f05661a0c17f878f199e38341bf8ed520ca467423f826f02ba02c44d182aa824f11fc1d840e781da018c073816500c6039c093806301ce03b434f813f100e1e3c09b8141233a013451882950b71050603180e702e904de03180e702ea018c07380ed027e201c3c787fb1c961ff48ce8ca7199e1b541468623030214749bf837b015e07fc44740e781da04fc3fd876b0ffa1d840738141048a055409b8b351bfe104a0aac13f100e1e3c3fd876b1c962794426909b13f21b541b690f7233a09ac1ee414181da039c09f87fd0ec2201c3c7814113ca426c4e58d6513f10506076813f100e1e3c3fd876b0ffa1d8409b83f1166a2e5485581131d3d04de076813f01221ff2073c0ed0281018e073812b00c604da0a0cb55143a34a46044137843a015c39d813f0ffa024409940638e8a1cec07b812b0d3e04dc004873b01ce04ac03180af02aa015c09f88050fb21fec3b58e4b0ffa1f1434182b305fe05ac0a083b90167148438780b282831d846978777186a2a74175814082d7002439d80e70256018c05781550bbe0cf4159868300ae1cec09f87fb0ed60bfc40287d91c961ff43e283b90167148492a90fd0eb63fdc1c483871372127405982b70f623bdc7ad8fff0a0a12bc225415580ae1cec09f87fd0ec23704797881f015e1cec5a48b17205614841af865b05623b4209fcebd25d5018e09e8057210a018a09ec00f17a904de1ef8a468257049434f80ad09f504960078e7481cf003c07b800901ce39d439d8b0115821a0c02b8b05099a1dcc08dc51d0a4203f67f580ae81cf03dc39d8a310c3e2c02070c1ad12f5035634886b2817b02bc05e857b03223f1c84c84570d8241340d7911d1fd2124c3669334817b02bc4f886b70af606447e390990afa115c46e8f1906ba447435540af817a035400480e101ce2ebc0958ba9093603f45d685f502361b8435786ad015e18947168e2f0af6082c7c9411b81ce02f4303811b225202f208dc0d501c227d405e80e709ea104c358804d15ae03be07580ee81fb038406a80e7175e27c410a40e781c2035409240e1a26a02f201ec03d00110356026800901aa02f40708af315ea13dc266849b047a06342ac87dd0f1e1e6c00d8a2c81c3097406ac0e10c4203f42a7811b017a035427a80e681ab035409f412f8bea002207ec0e101fa035409b815501c2046c05e812f09f2305c09e8c18825f046c070815501fa02f40978c150c021ba460c413f827e2d120aac12b01fa035408d80e7167d04fe30f80e0826f187c5a240fd8c42038608d80e1026e04fc05680e702aa03f460c8137027e02b4070811b01ce18740aac0d5168103f609f80ad230e03f40c6811b026e04fc05680e7077a0dc482980eb1ada18745bf81e91689050e159837f0ec504fe070827c826f04dc54b813701c204fa09bc00f017a1b9c72e40e1817a13dc070412f89f202f2070c58b01aa046c05e801b09ea038208dc00f017a02bc370818b023604bc72e8a92825f046c07e80bd015e1b8434584f709ea04bc5488e771505) (ReplayFast.packedGroup 6 0xdc00d805a806f007c01b8189143100de01b8e57006e007c0658c0480bf02c4137812680b7016c178807480b7022402d836703ca074c0e0806301da097c2bd85f1006e017c49c8b3d0cfe027416b865b0d4a1fec1e68e4b144202ba04ec05b04be03b47928b3c80bf022402d83d1082a017c3b387690f7e201c8f3405f8112016c1b381c107a21054076825f006e013409b82d70cb62cc202dc0830c6e1ff43b08089006e15ec84c8265013a022484c857b00be243420a8cc50a5a016a02fc0ed0a96018c49c80890af642641cd801304ca0fc41b9837900be0704486841f01420fcc09a40a187e62de203ac0750382342c01b4063814603cc79a87fd0ec20284044803700c602bc07f8173121903fe041857b04ca426404ec1c103a60b5c158824480c70224076809d0a3a018a04ec0a301e602242bd809d02ad03ce04480a3014200dc0ce817f06ce070433f8e9d04be279a051c0ed006e028472b8bdd14450286076854b011202841fc8412814302242bd909904ca028c02f81c1121a0284662824480bf028c75e87fd0ec202242bd8265213200dc98c82d7056203cc02f8b7881e702242bd82652132187c52a805f80be0912051c03700ea070468582e902d50286044825f006e491431a822f193241ea044c133011200dc075821c81131c4c01b405f8482491201bc04d01da022402f8037009a006c5fc408980be006c026803723c2017c076804d006e0224057857b04ca00242ff852d082a267c8768f93121a00fc99a8213043e03cc5de80828113017c2bd8089013b188c48b408980be03b4031851d0e0d018e8df909f0af6099437d802f23aa0b0a02fc0ed009a007c4478165115e018c266808906d6028c02f80af013a3af440287d90141017e75e88050fb21ff43e287b900bd028e02684cd1d7a20143ec87fd0f8a1ee42f780a28113007c0b2804d0d3e00dc37681a9003e013456c8221159d018e076801f02ca013401b8063159e03fc56c83790c3e099c4d4808881ff0134092838e80c703b407f834700c503fe026801f115e01ec1c740a3857e02ba02fd0870a4212ac07180e680b706bc0574023878a063c1b182bb046e008c4da818b018204e2011c41d05c5007e00f802303ba028c0e7800904be18dc3fe805b0382452c20b84150bce038c3b08f2900be18745bc88fd2259017e05180c50045007e02f80a3003e008a02fc02301da4a1407f800900b6028c31b87fd0f721ddc3b0869f06e2020402f81e303d23884376861d081a4d847ca8561082e0e741d740ff822a008a062cc8d03d1004e31b87fb1c96097c6b88ecd11a6188c00940238c42008c02b861d156a19fc44088870d3e01342dc873b065a18dc40187e30ffa1ddc3b087fb04be0ef41a3828f153e297c6fa8f290072071406281f1050208141048297155a15bc337866707d6170c93786230c5a031c1ff861714da0b9c13184570eae1d44057829b046214844698e111c320dcc0bd40c580720bc468983291f863de408e80c506e607dc891857310b649bc25780ae81b7144c05740238c42162c06480db004613cc07640238b1603fc0c180db180603b405186370ffa1d8412f804d01fe18744a188871bea497415a80e302d22ab473c8681004612a47969111139e253c0c68ce882d3497444380ed0966396a06dc0a30c6e162c02680ff0c3a0a140c1894301b62ad207fc61d04b2188454f858b043a03fc05780a30c6e201c3c788050fb21ccc12f82f10b160cf40648fcf21ae446c0c6839f016a09b48a9931b02d2147c13b40ff84b21e5a03ccaab029d004e4c680ae801b0bd407f81db00262f0400681250669003619a828d186602bc62480ad0019004e17a82b905a60a3462483bd06ca01e419a80ad002602040d5818f02a615ac98b42dd9d66402215ccb89051a0ef415c87ad06690a3614682ed17110a360268b03067a03fa0edc92f066903fe19a8b89056a286c04080ff015a301c83f8df9196e02ba07fca1b01d602b46034079986603fc03c85ef015e076c1e187890f0e1f1472586c70d8a188c32a8d0d2516140a0edcc33031a286a05cc907015d01e619a83bd0d7a02e415c4013978204b462289990102063c3718c49017208ec9bd873f03f60a3403c8b0316860b7400981da85f32f3c91642f385e602ba07fc54f0a3a40fc9ca400d801a301a05cc37306fe2dd45a94079847626641e08fe70f12195c3438d0d0ec20b5c5a980790b5a07041638b75017203fa17ac04d16050bb60328aa88557019c15542e3884a0f9a03cc5ad16ea4dec03c83a485bb0d8c78342d5a41207842bd81ac858b0b6c113842104c10af666e85011ab90a861b8923080f7020411d91f126f607a439f81dd05423acc298405f9e523cbc0e0805e80b30164057400f801e01ea15bc00f1f490ab600784768557003c3e742a7801e1d3a0dfc00f037d0a9600787488547003c9234295801e47aa13ec00f12fd09ae00783c884c3003c384425d801e3d7a122c00f223108e600783188437003c1e54219801e409210ac00f1475082e007898083eb003c6e841e3801e39720e4c00f1f0506f600791dc8367003c8a741af801e42fa0d6c00f239d06a60079036833f003c684418f801e3f7a0c5c00f1045061e0078edc82eb003c0d94155801e39920a0c00f0d7503a6007867281cf14147bb855481cb)) (q (ReplayFast.packedGroup 6 0x3acc0ce8241208501e604c836504b900de0178063025a04a401180a501320d94073825d0f5e1cfc7ca803704ae0494099406381320d940d4901106ca008c0738099017e06a403c825d1d2201340528063032a05140aa8cbf08da42d4023828921f20fca031c3650046026412e80630b0e1154099857d083e180c01fc03f2669018e1b291a50046039c05f803100d2008c1b280e7013202fc0d48079022a013409f80630d2604cc599808880f3062c2b488211e7a01e2052c13d0133026401180fb04b203fa04cc02301f601a400780ed0a420264052811500d604746618eb0814b008c0998f0100e5028e0118064812b025403580998352003c37640958352003c3768023012a039430f80fa812b008c00782b906720a7c034809500b6020c8b08060812b008c14f80950c3e045204ac069023a41843e387bb225e0182034c13100d101ae0078d2d02ae0d9405f928500d602540a791a50b5a083404c835704d6028c3338ee1007d028e65985ad0272029405180e9005a03d42bd81070fc2254a051c6c900620a94203803e8133008c00792850cde3acc01f841f026502561b2814108a2029469683d906ae277c338866b0cde0254309849309e101ae007815706ca4a14051815100d6117c03b8365017e11840d782cf04ad01ae007815706ca4a14051814f234a054403b800f250a055c05481af05ee19bc1678eb3266a06dc0804069801e01a4035808d012e026404d801d057604f45d3406986ca050408b815f017e01a40c78671038a0d5c1ad8031050647da0c7c55d015d057e0f881fb0575045e1b28141001e055c08b81fb0576087c249937282af0d9411f835b06b219bc95e411780d20d9405f8117029e4694759803106b6007c0e2821f0c2213940d641178dda028e0c985e280d3073c0fb821e80cf451c82b85aa801f1a540518023026e04cc0d4800f0d9e1b44458900704823b5c034400f87460d942bd811723220d5c1aa823f0482049401f85ab0152019c03b800e822f0b3408b8125883e109c81d4117859a0b3c1d183650af616ac12b811706a60aaa08bc36504ba15ec01f8251094d01a634a8365047e01a4026860f0c221b7c1d5834d01d21144054825100ee0f4c0a940c5804604ca051c0a3058e008c37f857b0265028e01185c7047e057c099406582ae0452011c065031e04940118129025a028c01b81e3018a00748cf88110435028e0c781250146008c0968129003a0d9411d835523ae19c433782c703c64e0c17e837d1dbe44b47eb8cb881473f140c78023058e04c408e8125003a0b043e3881505f2163c22486231f72028c2098ca7022d0b0674982c1026a0ac468b82fc8047063c092801d06ca0b0c16989ff06ca02040d5802302aa054c73d80f523310b4e0c78125003a0d9404081ab009a05540a98cbf08da451c16e42c38ce2402215fc1b503b602ba10dc66919a1063e11d8081035242bc376821b031d076e0ed81dd174d0aee0988220811f1af404e808f009a049c3d685b8812b029404a809b08e50ae6076861f01950ade050861f01390a7e0268134853706d406d428f9af248f467340ad815a04ca146c04d15b50a2e30f8a4883d318e40fd81e9061d00262218008850b11140044277885e0022136c4390011099e21e800884cb12740044263887e002212fc43b0011096624d8008846f17ec004423189fa1532112c4fd1ca102be28a80ae8443145c057421f8a3202ba102c51b015d080622b80ae83f7116405741f788b602ba0f8c533015d07a62a380ae83bb150405741db8a8a02ba098c131015d073e26080ae838b130c05741b5897602ba0d7c35f116902d605a81ae833b06d40ce41a189ee06820cbc491032d070e1458c0880270d9400941bf86ca46c20dbc4b7086500160278004835f11d41f1419d840206da0c7cc8b0c3504d62dc81350313187400d800c83071a84004417b809a05ea0bfc2b7086d05ee0fa842a82e7061c0e8416b856e43a20b4c543015d004e16784a2801b004c0064165802607ea0abc0131fb101860098060811f004c047413f8026131a090c013024104e60098392826f004c4d94135802635a2099c013066904ae009916e824f004c5e4411780262cea08ac013151903fe0098ab281f7004c55040f3802629c2076c013156d039e009888a81cb004c61d40cb80263142051c013182502860098a60813b004c5c8408980262932041c01316b9018e0098a3680b7004c607403786a2332a00fd1bf015d004e01b813f0d3a00dc04184d3006e020c09f869f0026089494484d90ad22442009c037027e06fc03184f3006e020c20e842500b6004c814801f1962016c0098037027e18dc403878f009a0a1406482532236087200fc05b0026007c01b813f0c6e20143ec8009154e2a7424d80e50439020e01b813f015a045c259869d01f603d49278075837e0a94163810280c7016c00f887d0c3e265202dc0371e0201cc279803680af0b1c0744013802600dc19c813e802700dc02b808300b60dac00f80750256013403186370ffa1d84196825f0d3e0a141c781831962497479780e3053e39e43048e290772014c01b80090c6e1ff43b08f2f0072038c40287d90f8a097c00f858d00263b1c057838507063ce4290875b154e30fc073849d038610b4258836e80eb0e6c0414063a0c6016e1a38082806f) (q (ReplayFast.packedGroup 6 0x6262429019206105560aa8259034d049e09e861d031104862668259160d03a6128812681bf037c06e80e8805f01341f2402782422b4c0ab4019805e009c00c83f2805700ac01380190d92090430a400d8bd60032010c0c503a60082184c0c50b210c1e9888222813b357c04e8d74808f011c146c2e702f500368fc800c8107020c146407b810601ea13fc27f0019035606a800c860b463c006417782ee00320fcc08303f10c0e04184ec83ab020c0ea42f9810648d217bc0831b610bd6041880f00190b9604182e485df0bbc00642ed8106132a174c4010019075e04181d685cf232c00641a1801a020c0d042e39d0600320ecc00d01060762170c0830d96003216ec0831c1d0b4e041853c85871e5400642c1810618fa15ec0830fcd0aee41d800c8573374c006427184e2003215bc08319a90ad60418b62855f020c99842ab81064722064c083019109e60418278854b020c72f429f810639a214bcd3500190a460418f40851f4cb4006428981063d4a141c083250d09de0418b2084db4a04006426ba4ca0032133c0831b8909760418e3c84af020c6644251810646b2127c08316d5092e871800c848b020c82940b7810602da11fcd33001908c6764800c8437334c00641fb81063c0a0fbce7f001907c604190e683d3020c7cb41cf8106226a0dfc6e1001906ee348800c836f1a3c00641b38d1a00320d7c68b0019069e0418bb6833b020c20941958106246a0c9c083076d063e04183b28317020c5df418981062ed20c1c083055d05e604189f882e3020c4fd4165810627da0b1c08315b5057e0418adc82af020c56f415581062f120a7c0831645052e0418b24828f1ac400641458d66003209fc08314dd04f60418bb88273020c594413781062f2a09ac083178504ce0418bba825b1ab400641258d5e0032057c08316d101ce0f58fce80df020c79b40658c3a187c59a80618036290202cc00d1a8e0cc400ec00d009a351c00e8061024100766a980831a8e007435e830902f20ecc1b28072803b0494026801d00ca020c2a786bd00de439c90b8059026101be88b823c80cb020c006801d024a153c35e8d4700ca01640da80af16d60d9419883b280b3153c35e852100b235ca032c083001a351c1988cea803b0034041806501c60134092854f0d7a351c65f833102560ecc8d68ceb02620d9400e8127234a45a4934806f003d01960068d470662013403281211aa501960328d468257343c55f811f0d0e4d0a094c36502620d62093c0831eb1049602680fb099904860418ab91575047e041841306fe2afa08bc08307e90456041800d0c3e29cc4e0410983c2092400686a90b3e06b2083c00d1316060a06bc93901ae1332080cc3d25da187c00d8aa281ff096404540fb89ee003207cc04d15dd03de198800c81eb046c08440f38c3a070a076c00d0d160eec8b640e79e860032072c1e92061036628e852100d1035e04f8df881970ad41598b1c818b181c00640bf844a12fc06b84f080433be401040b38a4206d2056c25909150286006868f0a3a1484278901901b5027e0a584cc813b097c6b3408f811e098c1338d5a811f358c1368d6a805b0a3c047809d005a338a04ec2630579023e6b982631ac102260528d42810744d4006406b8262228202ec0eb00b9019600680618d5e06a202dc605001b00fc0064035840211a2011c51d003d003e224897d0401003600680f700b50036006800f026600d40658023011d016e0078133026e135a02cc17d0461003e02c83a3001a018400d800f00b60ae41fc80e500ca148404189870892391c486841510921edc725806a81071f2440b806ba69e0e6c04140658af6080407e8f7f221e051c0dd807880b30a7c0068127001a018400d806500b20ae2032c01b06f203fc0328253049e02b479f40659936092c2eb4061801e027201ac04d00b204d2006c00d0a9e13ea006c61f001e062407d813d009a04d402c861f01e6028430e800d057200d43bc877d1d26206479491c5038201aa01ac61f02420ae407980a10c3a00342bd8f7910a208bc30c81650402047c03082b9045e059430f812101e64974050861d001a04ac044803502722ccc8ea40358af608bc30c84511162187c2d786851a22058c7b78297190a02c41948291038200d46d08461121901862bd822f0c32112415a861f078e027c6538fad234202c440b86511f0a069c29382770901016627d86e300c2078c03286e303c606a415b80eb1d9e0162056c7751ef102966a582671a8d028e6a0809984da350a04ac66f0cd61784248834a80f306d407c407385c203640884069826202ba033c20108c9018e15986871d5500fe27a80b3015900de0b88230805b35bc2808d72801f003c09e80630129003e01b861f103a003c062803700ce187c041806301464a14034803f0056005c01681bf01c61a4a01fc57b06ca164404c860308aa107c01f406b905204e2033c365058e01ac0079285018a15ec05f8067048901ae03982c7036601aa039c57b018901ae062800f250a0ce41b2812d0131018e06280630382003c94291c280c701340628023001e4a1403480370c3e0ae409a842300c604f419c806b01ca01cc041811d025214842048d2f00ee1d7c691846a80c7381400784f30dd900de0118079006e018c09680a506ca039c09980998af62e7c2d584270062) (ReplayFast.packedGroup 6 0x1524244823e801703ec45280c1094e02ec036825b0579001e07d8007001a082402d92db04521c34005831b16363564165936f0696025412e819304aa07a47c4809708164422005c00d000e0824005805b004a160411c4025801a06ec18d88f90639002e00684e10645001e006802519520bc401984eb09c640646638d491a8a013c0618167021611e4393800724020b944528a6b1a6233bc1c58d4c800f00340038025055600cc0dd84df02ea00ec6a082f1195213ac66380c309c635240b3810b0e4a1eac80c8d450016351a01dc03f080601242d08e808067001c01f8033007a022402285a31c1500ce006802519520bc401d8cef00de350422e8463008e323c0198cc680df00ec67788a5004a24440608d31016229ac6a6826f1a8611f4037800704be352c09682130352344c4a982570e6e34fc0ad879e80df0094003803f001a14dc022803b029a02ec22f8e6b19ea229415f4045809a00f404485a300924b848cc81ee804b0034003803f05e2013465f9033008a00940de810d097e03448758ef50136402c6638cdb02fa064c19e8122800f003402680a31a8601bc06a8d4b01121adc12f803b1a82118c84e800702a101be68280a31a86375401f804d025a01bc8b58109007a01cc45293790352078c12180c114d6064c6928d311a9a34fc058847d02b607f2037cca9025a341401f804d0352078c04c806f042e0a046988d25048e28cc09a80eb139901be006822300de0ad41528307055e0a4418d84e700ed0266051809904460ad44a940999a0a00e401f804d042e34c41408d2504d2091c34d89cf151603ac51a402f807e026412c802f1391028e051809b881e3e8c6a3800d09d6490c21b830303e2026c8749271037219bc271803f198e35242a88d4d009e059c17780a71a82382c026803103c2010c0f640a784c602d46a582171a61028e26f800d04620aa42718485092207c418180779a9215446a68d3f0d7e0402023c00d03760134273810f019e0a6c84e814d035202fa01dc00d02de07ea00bc16d007e00ea006c0fb002e198c00680471eba06aa023c00d06e2005c3318266801b03ec023801709d6003406280c9043a32c40c68073807a0b74083400d802e00fc0238073019208746588e0b031a04440b6800c80e70314023c017009a011c0db84e100e60872023c047002e138402681b700e742647c9857b1f8e15f421382950afe06c2023c017019232c40c684eb19de0a0c044401f838a036a00bc047002e20a40514017808e031407d81df003e005c6a388a5018227a200bc01f008e031400b81f701f60554053807300ee09640994073808e031400b81b7028a00fc0ce804d029601cc0af401f808e07940e080c5002e06dc0a286b7007e067401080fb009a15e47e9841520c60c2413e81ad01be0ac400f8d47014e035c12c916502bd029e0b2825902e1007e9bc80b6802f011c00b882903a6031413885790b4a064435b80fb048a09f418480d301ba093c0a9801f08c233d200bc04701f6013400b803f014607040ef80a7017a287c6058b57160e04ec61b40bd814e03ec145804d06fe0f1c26682d302420152053c047018a07dc55840a581221e2403ec7d500e3446c3288fce802f011c06280fb009a00fc0db8021028a1adc2be90630612005c03e80a3017a38fc994820f00e241e405382f9114a05fc05288ba817b07dc11582b500de10dc08c40a3808e031401f802121e901f602380c503be43d203bc047018a07dc312812f1c5e450c00d857b01c209e4115407381d61a4c05e4047808e062410e404781f601dc977807700e6011c01f807d009a063405085550faa1ee407880ad166e2d3c0518ac281e3013459c8ac516a2028e139912480ef01cc023807d0d0e0dfc03b818d0142259a03bc0fb031232c2039c0fb024e011c03e80a100e6062c3108189027d01ce0568116808f00fc03982e701f601cc03b8d47037e06bc03e804d008e0aec0f88289055e05fc26e82ad014605cc740822281db06fc241404780e601dc6a380f1035e01f4026817b05c205ac051804701d905ee0df81af009a029c13f828702fe088c051804902f503b66a381bf035e0134170816b01464b84705817b03a20124021822301da078c15240ed844a053203bc0fb00e606fc0d7807d009a4de4076828926221374156817304463a040f18db300ed03c6039807d037e06bc02681b502d2086c11f84f120320c0410a816b040a0b3432640e58e3e03c2039d2b501ca060c07d81010336311c12c803f00e6070a0cdc2df031300fc1b8807d01f601340c48081034e0be4236846925c2382c12488cd041a0bdc1114183809a0fa209ac1e31511039609a82c30191024e0df820101c901f601f81b300b6051407d804d03d61254120807d01263b4c12482ed033501f624a81b300b60514026807d25c2255c11482490336081c176407d892a06cc02d846d00fa066c047818304f6137c13082288337016c026822b045a080c0cd42418366016c0a286b7010226d48ec8405089e340417b41eb81f601346a381a701f6351c45281b300b6051435b804d01820b74115822d040614fa060c0c10305069e16e818981021b4c15082c8816707ac75c40a18166028203bc2e7009a4de40768ee7094e40c403b8201044a00fc1c841379cc6062209ac1350c3a04da0bcc61d02f1)))) (q (q (ReplayFast.packedGroup 6 0xd3c0bb8288800b06340c28fce800300bc00480010c4a031400240098012000401786250082279c31190071f8e3e4c0e084150846080459c84ab01d6123a004c001005e1894002c01516a100060268005000218940af40058002013411e80fb099a000e0c680f48003002400186250d7a188c00880090c4a000440980fb027a046c7574001801200ac0008625000a00fc0ce40058ec20acc16b81cb0d0a15c43f98e9f03e612ac00288bd0a3a03f2002c039019a03ac256800501f6056469e813c807303340b3803f033a03ac2568004801300ac2dd85b300a2000c000862b0c4a18b4342837f00922e5402587890f161d843d18d2f0b360022015c00300020acc31586250c5a00ac73e8597008d00ae00182b30c4a1af431180fb002204f408d8e8480230dcc09f858f03f1000e31080018c4a00040c580c50002189431188b1045e000c3af8f17235602bc015857b200e06542088191036e082a001cd2f038203147e340018002031400182b30ebe3a4c3b580531cf9000e5f68d2e8003000415986850006013c02885b703e616cc2dd8039172a014c74987a30fb634bc74f81c700ae43fc0088167019a20940028725095a0392008d0ff0a3a34bc0e380cd095245dc03484af00221e6420d800880af000402780531d263d52029c6850c5a18ac00080510b6e00e45ca85bb0b660dfc15986250f1620541e183c10daa0574149825305ae1d943af87a50dfa03341858ead06860a1201cc37f0071013e1bf82b31cfa00e63b6876f0ec21e2c6b2400380020acc31280391cfa000c5c3403986fe0acc315862d0d0a16dc02787790eee3a4c3b78789172a0f0c7988038809f1a14316862b000201442db804f0c4a0bac5c3404f85660b5c0a1880b22e63afc3af815d05263c5c37e80cd061606341c084ff09563c8401f8b7680730dfc15987790eee3a4c3ed87891d3e031c1e183450781000e3b6876f0ec21ddc3c583ee80031894000818b003604fa000c2b30c4a18b4342837f0072013c0008003010a0bfc405876f039a1e2c3a1829d078100e6312837f056618ac3168685009239f45ca85b703e616cc2dd804b0f121e2c3b087f30f460b6469780c7007207343a0832b07f60022025c3c30782056411a40498e0a1dbc40c878b0d8a0f0c05583c0808f15c4159837f0d0a018c17d8e8502ba1dc43b787e30f16170c1e08053046900f61598813102a20643b0876f0f1e0b6493b8b94800f021c0034035828e001a014c125000d005e02d80fb000e0be407b803d024a06cc0c082e503c606a42df814103ce0a7c0a4803508da11a401480170892183c1628211032e001c02680f709e212a46588897008e046c06589431609011e01f8897023608742a5907f131e28e2022c93309c609b2021c007024a078a01ec2e901f6060400389f101ee01342bc8125036600fc0108fc71f260b8c0c882a3038210540d480fd03ce0ac4311803d10921f043dc87690faa1f4416b8ff70ab20964587403d927209dc0eb819d01161d8c12c80f88077047414c8130806f2b140af837f161d00be07b8006805307c401b4015800e187431086bd009a03dc52588e1158a052c2a9807b163100360a1917310163a8c75f815d009e017a005c007028e023c04e4007800e07dc062800b005e001c006802904460c5c147400b800e00340dd802f001600fc70592e1002a0864189828e8053001c0df800d037600bc80f800b009a033c01d8029002a213c13f81a5015100be01d80290016005400381bf001a06ec026803d066e00bc12480430446213c0d24043807a001c00581bf001a0ae49b181bb005e0c8468e86d7007e2672017c007008a002c01f800d037600f418881c900860ae40fb83ad0426085c1d381bf26c64b8407d804d2726090c036802f0c2d0116005803f001a06ec003803d0622072402182b903ee0eb41098217074e06fc9b192e101f6013436b84f1272619b4121910f00da00be22e8d47005e2a7c4e78a8b027e39dc51a403d800e00340fb81bf0376086c18f92fb24860c6c15882c7042e0a1c1098015000e0f540b4803d06e21cb201ec007001606fc00682b926c600fc70592e1002a03ec0dd804d048601d4887804308ba01b46a3802f139e2a2c83f8a348077001c2a48007049600a41108007049633d2014c0070052002c01f8e0b00664b840df81a903c600ec06d866d221d00ee005803f000e382c01982008053001c005803f1c1600a4019c17705ce0892014c169000d00560058015005200cc01f842a8067039c003400b807e001c0fb80fb037e00340dd800b01c600cc039803d0302009498884a70176119c0228047074e0c5c88f8049030e00ec1098537052e4e4c76b806d139e187415e4049800e03ec01284a701764de400681bb09ba06d405f814c8077003400380fb0016038c019803d004a4c4425380bb08ce011402383a700e6060401d4047800e07dc00681bb0436139c26e8213063e061c02582cb058e4e4c0814045800e03ec0068bbd07c200cc01e80730302002c071803b800e03ec01284a701764de40a68225012500ce00381bf001a06ec18084df09c600cc02b81bd0436102c3ff8cf50409002e654800703ee013465f8033018a002a019c00703ee03b42e584e3047d002e026916b000e03ec0df8073007a06a40f188a5157a090c682800b004b) (ReplayFast.packedGroup 5 0x133400882f1000e17c4010818d02be055c12c812f046e1a1c00e82d3056e4d0c00a85908043133400880070006038c01082590ab21f4c7258023025e020c5858005194d008e00384cd04b215643e98e4b004601540ab40238366133434392550d8602e4311891103cd008617880e3161e1a1c4b385210172063c6784011800e00840178ac5158e187c512803f099a0964008801c804309ac0178a250c3e2b12005c03f023e2bc2004c03f06c601ac09481310ce20b3c1198069043e45a40ed824f0ac6123486c8017197e10dc00540058c92191c002400380860024010804d00060d02010c003009a002430e8852800701340048003004203ec01f84cd04b206347e787d50fba1ee43c7879b1456353c2684021807e00bc0108009000e000c0e7815701f6133412c8059025622942c88015026e058c535820d00fd00560e280791fa6037422e821e8007013407d800700121334587815f005e000c0204009807e00ac0ce8023001200bc00a80ef029d00ae01f8023005a06346b6802b001200bc59c8b19016623940da80d8805b00ac07d8009005e2d2a015c0fb0056002430f861d005e2d2400d8a4480570024012c03f005e00943c4809100c9009601f818d005e1e6c01280611ed10096048807c804700fc004800701f6008c0178b3d16be02945a640238012001c0178138802300fc0d3400981f600fc004819d05661a4c6fc8415040203f403381dd2061002601f8009002239bc07d8938802300fc00380091d3e1d843c487670fb2304407d80711271002674f87670f7e421c3b087890ebe392c1598df9000e03ec13980110202329c1bf8cf9001100460c6805c801304ec36a89851862008c2c84007807e001c01781af00120bcc0089253051a0084012802b0af6067a015c03f000e0024179801124a606fc01781af051a06a40268fd5004219bc16880d3029a1184887402581f6013425e84bf07a60aac0184011807e068404680fb05760abc17c81f11aaa0b7400b81810012001c20a802f009a06fc0d782e703b20a240fa851d09ba0b540b9822705b60704153846905621124008819d127215543ea87dd0ec21e3c16b83c3157e0dd4566401190923a647d04009801205dc01781bf035e05a409882888013001c019803f035e382c2bd80de800f03ec01781bf035e00249bc88a5004a00440d482e1000e00cc06f860b2061001e01f80fb005e06bc0df800926f206a414484dd03c6009425380bb26220bd40a680451f2605cc0038226802300bc0df81af02d20bcc10d828906920502004c1bf0016137c2718301042a002400880452031004601682048013086c01781bf035e)) (q (ReplayFast.packedGroup 4 0xdfc74f875f0ec2392c3b58789194e1b545ca83c10786000423f826f02ce0582001c04d005e00fc001800501d6001c0048b3d1822067407d809f001609dc0088d2f0ece1d843ec878900e1004601f800301d606740c680071822070412c85590fba1e3c17e879b151d002e01f8003000a03ac0ce80fb013e06340038009167a0acc608876303823f1c0794009807e001400180eb033a00240058b39056600f465386871d5e000423f8011172a0bec089810504ea050c07d81a3013e09341328054802300fc001800501d606743b7878b1d5a03ec04f400b807e0024002800301d6067407d803f01fe027a004c03f000a000c075819d000e09dc1bf8b39060a00fc075819d004a027a002c007000a00bc01b803f002203ec2668007000a00bc00580270006038c12c85590faa1f743c780090076007416e873480130dcc01380190016055c3cd8a3903fe0022008c0fb099a001c002802f0016000c01380e30302063405c8157099a14840af8259015a4534041841504e63f4c15b400581f600441788007099a00540c0801701d20b0416e8005161e057c5838687000234f48c980a115a205b44ef4005807e096400e8e331c6200140ab4015899a00441788007002a00840c68df7005206a40c74021899a057c0ab82590d0e046c4004015807e) (q (ReplayFast.packedGroup 3 0xc00580071446153c026823d000a000401789e717da0032005c02f007e000c0058a1710b228240038a23000a0004026823d13ce0dfc7e381c122e614747c984150b221fc4007801e8017000400380030013002400d8bdc801300140008003009a08f4004802f03322fb41e3400980360002002c001000604540b84001800600040bc803f000a00040268003047a001c00483710102466c30e8a1d0aa61c0c11d80130e7e0752004c00304390016001826b043900060038003009a08f45118001005e279a000c03f143205c4504837f0002038c10e8371122202043fa8181002e054c38183c3143e04c42e887868003) (ReplayFast.packedGroup 0 0x6a000c00380010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32034 : (runProg 6 (evenMask 217) (s32034,get4 s32034 0) p32034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h54 h64 h68 h76 h78 h84 h100 h102 h107 h108 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z945 84),(R (R Z4844 u76 76) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1675 1),(R Z5771 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2694,(R Z7512 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4241 u120 120),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1167 71),(R Z5257 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1998,(R (R Z6714 u4 4) u68 68),Z1998,Z1998⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z490 u76 76),Z4418,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1366 u28 28),(R Z5405 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2310,(R (R Z6794 u4 4) u68 68),Z2310,Z2310⟩,Z3333⟩,⟨⟨Z758,(R Z4662 u120 120),Z758,Z758⟩,⟨Z1566,Z5565,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6918,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1014 84),(R (R Z4901 u76 76) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1746,Z5826,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7698,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4274,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),Z5296,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u38 38),(R (R Z6734 u4 4) u68 68),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z618,(R Z4482 u100 100),Z618,Z618⟩,⟨Z1391,Z5433,Z1391,Z1391⟩,⟨Z2404,(R (R Z6817 u4 4) u68 68),Z2404,Z2404⟩,Z3415⟩,⟨⟨(R Z809 u76 76),(R Z4700 u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1589,Z5611,Z1589,Z1589⟩,⟨Z2596,Z6962,Z2596,Z2596⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4010 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),Z5212,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1839 u44 44),Z5855,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u54 Z2879 54)⟩,⟨⟨(R u71 Z370 71),Z4311,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),Z5321,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R (R Z6751 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u78 Z684 78),(R Z4510 u100 100),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5482,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3488⟩,⟨⟨Z864,(R Z4771 u76 76),Z864,Z864⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5641,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z7058 u28 28),Z2635,Z2635⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4192,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),Z5233,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z1957 102),(R (R Z5986 u4 4) u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2951 121)⟩,⟨⟨Z436,(R Z4360 u120 120),Z436,Z436⟩,⟨Z1317,(R Z5355 u100 100),Z1317,Z1317⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z6773 u4 4) u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z719 7),Z4627,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1533 126),Z5508,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2488,(R (R Z6860 u4 4) u68 68),Z2488,Z2488⟩,Z3564⟩,⟨⟨(R u84 Z904 84),(R Z4803 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1649,(R Z5687 u100 100),Z1649,Z1649⟩,⟨Z2661,Z7334,Z2661,Z2661⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z952 84),(R (R Z4865 u76 76) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1695 65),Z5778,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7588 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4247,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),Z5272,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),(R (R Z6718 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z515 u43 43),Z4431,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1373,Z5410,Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6798 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3372⟩,⟨⟨Z775,Z4670,Z775,Z775⟩,⟨Z1572,Z5575,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6923,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3963 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5196 u100 100),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1758,Z5831,Z1758,Z1758⟩,⟨Z2834,(R Z7752 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z333 71),Z4284,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),Z5301,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2083,Z2083⟩,(R u108 Z3105 108)⟩,⟨⟨(R u78 Z628 78),(R Z4490 u100 100),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1422 84),Z5442,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2417,(R (R Z6822 u4 4) u68 68),Z2417,Z2417⟩,Z3427⟩,⟨⟨(R u1 Z825 1),Z4706,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1594,Z5625,Z1594,Z1594⟩,⟨Z2610,Z6977,Z2610,Z2610⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4022 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z5217,Z1079,Z1079⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,Z2885⟩,⟨⟨(R u1 Z398 1),Z4319,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5327,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6755 u4 4) u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3243⟩,⟨⟨(R u78 Z692 78),Z4567,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1476,Z5488,Z1476,Z1476⟩,⟨(R u107 Z2444 107),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3503⟩,⟨⟨Z882,(R Z4777 u76 76),Z882,Z882⟩,⟨Z1633,(R Z5650 u120 120),Z1633,Z1633⟩,⟨Z2644,(R Z7108 u28 28),Z2644,Z2644⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4206 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5239,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z6002 u4 4) u68 68),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,(R u121 Z2956 121)⟩,⟨⟨Z454,Z4371,Z454,Z454⟩,⟨Z1336,(R Z5361 u100 100),Z1336,Z1336⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z6779 u4 4) u68 68),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z725 7),Z4632,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R Z5518 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2499 108),(R (R Z6866 u4 4) u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3570⟩,⟨⟨Z908,(R Z4812 u76 76),Z908,Z908⟩,⟨Z1653,(R (R Z5695 u100 100) u120 120),Z1653,Z1653⟩,⟨Z2665,Z7364,Z2665,Z2665⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R Z4878 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1704 65),(R Z5787 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2764 117),(R Z7633 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4255,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,Z5285,Z1191,Z1191⟩,⟨(R u71 Z2022 71),(R (R Z6723 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z540 u76 76),Z4450,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1378,(R Z5419 u100 100),Z1378,Z1378⟩,⟨Z2339,(R (R Z6805 u4 4) u68 68),Z2339,Z2339⟩,Z3380⟩,⟨⟨(R Z780 u14 14),(R Z4682 u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1580,(R Z5584 u120 120),Z1580,Z1580⟩,⟨(R u54 Z2566 54),Z6931,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3983 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u53 53),Z5202,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1791 u43 43),(R Z5840 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2849 u53 53),Z7789,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z342 7),Z4294,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5306,Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R (R Z6742 u4 4) u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u78 Z635 78),(R Z4495 u100 100),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1429 84),(R Z5452 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2428 107),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3434⟩,⟨⟨(R u65 Z845 65),(R Z4723 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1600,Z5630,Z1600,Z1600⟩,⟨Z2619,Z6983,Z2619,Z2619⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5222,Z1088,Z1088⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5872 u120 120),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u54 Z2894 54)⟩,⟨⟨(R u65 Z418 65),Z4339,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,(R Z5337 u120 120),Z1282,Z1282⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6759 u4 4) u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3247⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4577 u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1487,(R Z5496 u120 120),Z1487,Z1487⟩,⟨Z2463,(R (R Z6849 u4 4) u68 68),Z2463,Z2463⟩,Z3521⟩,⟨⟨(R u84 Z892 84),(R Z4782 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1638,(R Z5667 u100 100),Z1638,Z1638⟩,⟨Z2651,Z7155,Z2651,Z2651⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4223,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1141 7),Z5245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R (R Z6022 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z462 u14 14),Z4391,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,Z5381,Z1341,Z1341⟩,⟨(R u107 Z2241 107),(R (R Z6784 u4 4) u68 68),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3319⟩,⟨⟨(R u71 Z740 71),Z4642,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5529 u100 100) u120 120),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2509 57),(R (R Z6872 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3577⟩,⟨⟨Z917,(R Z4825 u76 76),Z917,Z917⟩,⟨Z1657,(R Z5700 u100 100),Z1657,Z1657⟩,⟨Z2669,(R Z7446 u28 28),Z2669,Z2669⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1005 84),(R (R Z4891 u76 76) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1735 u38 38),(R Z5820 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7649 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4263,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),Z5290,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2036,(R (R Z6729 u4 4) u68 68),Z2036,Z2036⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R Z4459 u120 120),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1386,(R Z5428 u120 120),Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6811 u4 4) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u78 Z798 78),Z4688,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1584,(R Z5593 u100 100),Z1584,Z1584⟩,⟨Z2576,Z6950,Z2576,Z2576⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3995 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1056 117),Z5207,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1819,Z5845,Z1819,Z1819⟩,⟨(R u117 Z2865 117),Z7830,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4303 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5313,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R (R Z6747 u4 4) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u78 Z679 78),(R (R Z4503 u100 100) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1438 84),(R Z5470 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2433 107),(R (R Z6834 u4 4) u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3446⟩,⟨⟨(R u65 Z853 65),Z4730,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1604,(R Z5635 u120 120),Z1604,Z1604⟩,⟨Z2629,Z7003,Z2629,Z2629⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4040 u76 76) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,Z5228,Z1107,Z1107⟩,⟨(R u117 Z1911 117),(R (R Z5970 u4 4) u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z427 65),Z4350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5346,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),(R (R Z6767 u4 4) u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z710 7),Z4586,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1497 u125 125),Z5501,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6855 u4 4) u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3546⟩,⟨⟨Z899,(R Z4794 u76 76),Z899,Z899⟩,⟨Z1642,(R Z5682 u100 100),Z1642,Z1642⟩,⟨Z2657,Z7301,Z2657,Z2657⟩,Z3762⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4230,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1158 71),(R Z5252 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z6558 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u78 Z483 78),(R Z4410 u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1362 u28 28),Z5397,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2280 108),(R (R Z6788 u4 4) u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3325⟩,⟨⟨(R u71 Z748 71),Z4648,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1557,(R Z5548 u120 120),Z1557,Z1557⟩,⟨(R u121 Z2535 121),(R (R Z6881 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3593⟩,⟨⟨(R Z940 u20 20),(R Z4832 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5707 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2677,Z7481,Z2677,Z2677⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z947 84),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1689 65),Z5774,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2696 84),Z7513,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4242 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),Z5269,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R (R Z6715 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z496,Z4419,Z496,Z496⟩,⟨Z1368,Z5406,Z1368,Z1368⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6795 u4 4) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3337⟩,⟨⟨Z764,(R Z4663 u120 120),Z764,Z764⟩,⟨Z1568,Z5566,Z1568,Z1568⟩,⟨(R u121 Z2547 121),Z6919,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3943,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z4902 u76 76) u120 120),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u102 Z1755 102),Z5827,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2825,(R Z7734 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4275,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z5297,Z1210,Z1210⟩,⟨(R u102 Z2058 102),(R (R Z6735 u4 4) u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z620 u14 14),(R Z4483 u100 100),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1392,Z5437,Z1392,Z1392⟩,⟨Z2409,(R (R Z6818 u4 4) u68 68),Z2409,Z2409⟩,Z3422⟩,⟨⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1590,(R Z5614 u120 120),Z1590,Z1590⟩,⟨Z2602,Z6965,Z2602,Z2602⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4017 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z5214,Z1070,Z1070⟩,⟨(R (R Z1842 u4 4) u44 44),Z5856,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R u54 Z2881 54)⟩,⟨⟨(R u1 Z389 1),Z4314,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5322,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R (R Z6752 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u78 Z686 78),Z4558,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5483,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2439 107),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3491⟩,⟨⟨Z869,(R (R Z4772 u76 76) u100 100),Z869,Z869⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5642,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2637,Z7062,Z2637,Z2637⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4195,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),Z5234,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u102 Z1963 102),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2952 121)⟩,⟨⟨Z440,Z4362,Z440,Z440⟩,⟨Z1325,(R Z5357 u100 100),Z1325,Z1325⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z6774 u4 4) u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z720 7),Z4628,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),(R Z5509 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2489,(R (R Z6861 u4 4) u68 68),Z2489,Z2489⟩,Z3566⟩,⟨⟨(R u84 Z905 84),(R Z4805 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1650,(R Z5688 u100 100),Z1650,Z1650⟩,⟨Z2662,Z7337,Z2662,Z2662⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R Z4867 u76 76),Z958,Z958⟩,⟨(R u65 Z1698 65),(R Z5780 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2757 117),(R Z7590 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5274 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R (R Z6719 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z519 u43 43),Z4439,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1374,Z5411,Z1374,Z1374⟩,⟨(R Z2321 u61 61),(R (R Z6799 u4 4) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3373⟩,⟨⟨Z776,Z4674,Z776,Z776⟩,⟨Z1577,Z5576,Z1577,Z1577⟩,⟨Z2560,Z6925,Z2560,Z2560⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z5198,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R Z1762 u100 100),(R Z5835 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2842,(R Z7753 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z336 7),Z4286,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5302,Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R (R Z6739 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u78 Z629 78),(R Z4491 u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1424,(R Z5448 u100 100),Z1424,Z1424⟩,⟨(R Z2423 u43 43),(R (R Z6824 u4 4) u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3428⟩,⟨⟨(R u1 Z827 1),Z4707,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1595,Z5626,Z1595,Z1595⟩,⟨(R Z2611 u118 118),Z6980,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3663⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4023 u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u54 Z1080 54),(R Z5219 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5866 u120 120),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z2888⟩,⟨⟨(R u1 Z401 1),(R Z4322 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R Z5328 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6756 u4 4) u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3244⟩,⟨⟨(R u78 Z695 78),Z4568,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1481,(R Z5491 u120 120),Z1481,Z1481⟩,⟨(R u107 Z2446 107),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3505⟩,⟨⟨Z884,(R Z4778 u76 76),Z884,Z884⟩,⟨Z1634,(R Z5651 u120 120),Z1634,Z1634⟩,⟨Z2645,Z7112,Z2645,Z2645⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4208 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5241,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z6006 u4 4) u68 68),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨Z456,(R Z4374 u100 100),Z456,Z456⟩,⟨Z1337,(R Z5362 u100 100),Z1337,Z1337⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z6780 u4 4) u68 68),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z733 71),(R Z4638 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5519,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2500,(R (R Z6867 u4 4) u68 68),Z2500,Z2500⟩,Z3572⟩,⟨⟨Z909,(R Z4813 u76 76),Z909,Z909⟩,⟨Z1654,(R Z5696 u100 100),Z1654,Z1654⟩,⟨Z2666,Z7377,Z2666,Z2666⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1000 84),(R (R Z4880 u76 76) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1706,Z5788,Z1706,Z1706⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7641,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4258,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z5286,Z1196,Z1196⟩,⟨(R u71 Z2023 71),(R (R Z6724 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3055 121)⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨Z1379,Z5421,Z1379,Z1379⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3382⟩,⟨⟨(R u78 Z787 78),(R Z4683 u120 120),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1581,(R Z5585 u120 120),Z1581,Z1581⟩,⟨(R u54 Z2567 54),Z6934,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3986 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,Z5203,Z1051,Z1051⟩,⟨(R u107 Z1805 107),Z5841,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2862 117),Z7790,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4295,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z5310 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6743 u4 4) u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3119⟩,⟨⟨Z641,(R Z4496 u100 100),Z641,Z641⟩,⟨(R u84 Z1431 84),(R Z5453 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2429,(R (R Z6830 u4 4) u68 68),Z2429,Z2429⟩,Z3437⟩,⟨⟨(R u65 Z847 65),(R Z4724 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1601,Z5631,Z1601,Z1601⟩,⟨Z2620,Z6990,Z2620,Z2620⟩,Z3686⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4031 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1089 54),(R Z5223 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u102 Z1902 102),(R (R Z5954 u4 4) u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2897⟩,⟨⟨(R u65 Z421 65),Z4342,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨(R u108 Z2164 108),(R (R Z6761 u4 4) u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3254⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4578 u120 120),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1490,Z5497,Z1490,Z1490⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6851 u4 4) u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3522⟩,⟨⟨(R u84 Z894 84),(R Z4783 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1639,(R (R Z5669 u100 100) u120 120),Z1639,Z1639⟩,⟨Z2652,Z7200,Z2652,Z2652⟩,Z3758⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4224,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1146 7),Z5246,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R (R Z6026 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u78 Z472 78),Z4392,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1355,Z5391,Z1355,Z1355⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z6785 u4 4) u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3321⟩,⟨⟨(R u71 Z742 71),Z4645,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,(R Z5530 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2515 57),(R (R Z6875 u4 4) u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3579⟩,⟨⟨Z932,(R Z4828 u76 76),Z932,Z932⟩,⟨Z1658,(R Z5701 u100 100),Z1658,Z1658⟩,⟨Z2671,(R Z7447 u28 28),Z2671,Z2671⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3895 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),(R Z4892 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1737 u38 38),Z5822,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7690 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4264,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1204 u20 20),Z5291,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2047,(R (R Z6731 u4 4) u68 68),Z2047,Z2047⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4460 u120 120),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1388,Z5429,Z1388,Z1388⟩,⟨(R Z2347 u125 125),(R (R Z6813 u4 4) u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3388⟩,⟨⟨(R u78 Z799 78),Z4691,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1585,(R (R Z5595 u100 100) u120 120),Z1585,Z1585⟩,⟨(R u54 Z2579 54),Z6953,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1058 117),Z5208,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1821,(R Z5850 u120 120),Z1821,Z1821⟩,⟨(R u117 Z2866 117),Z7834,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4304 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),Z5314,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6748 u4 4) u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,⟨⟨(R u78 Z680 78),(R (R Z4504 u100 100) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1443 u76 76),Z5471,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u107 Z2434 107),(R (R Z6836 u4 4) u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3469⟩,⟨⟨(R u65 Z854 65),(R Z4768 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1605,Z5637,Z1605,Z1605⟩,⟨Z2632,Z7024,Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨Z194,(R Z4042 u76 76),Z194,Z194⟩,⟨Z1108,Z5229,Z1108,Z1108⟩,⟨(R u117 Z1914 117),(R (R Z5974 u4 4) u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z428 65),Z4351,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5347,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2187 u110 110),(R (R (R Z6769 u4 4) u28 28) u68 68),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z713 7),Z4587,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1498 u125 125),Z5502,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2485 108),(R (R Z6856 u4 4) u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3547⟩,⟨⟨(R u84 Z901 84),(R (R Z4796 u76 76) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1643,(R (R Z5684 u100 100) u120 120),Z1643,Z1643⟩,⟨Z2658,Z7314,Z2658,Z2658⟩,Z3763⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4231,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1161 71),(R Z5253 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z6562 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u78 Z484 78),(R Z4411 u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1363 u28 28),Z5398,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z6790 u4 4) u68 68),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3326⟩,⟨⟨(R u71 Z749 71),Z4650,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,Z5550,Z1558,Z1558⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6883 u4 4) u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩,⟨⟨(R Z942 u20 20),(R (R Z4835 u76 76) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1668 1),(R Z5765 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2678,(R Z7502 u28 28),Z2678,Z2678⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z948 84),(R Z4860 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1692 65),(R Z5776 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2701 84),Z7520,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4243 u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1171 71),Z5270,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),(R (R Z6716 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z499,(R Z4422 u100 100),Z499,Z499⟩,⟨Z1369,Z5407,Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z6796 u4 4) u28 28) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3339⟩,⟨⟨Z765,(R Z4664 u120 120),Z765,Z765⟩,⟨Z1569,(R Z5569 u120 120),Z1569,Z1569⟩,⟨(R u121 Z2548 121),Z6920,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),Z5193,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1756 102),(R Z5829 u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2830,(R Z7735 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z331 71),Z4282,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),Z5298,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2071 102),(R (R Z6736 u4 4) u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z621 u14 14),(R Z4486 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1393,(R Z5440 u120 120),Z1393,Z1393⟩,⟨Z2411,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2411,Z2411⟩,Z3424⟩,⟨⟨(R u1 Z817 1),Z4703,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1591,Z5615,Z1591,Z1591⟩,⟨(R Z2607 u118 118),(R Z6972 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4018 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5215,Z1076,Z1076⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5860 u120 120),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R u54 Z2882 54)⟩,⟨⟨(R u1 Z392 1),Z4315,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5324 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,(R (R Z6753 u4 4) u68 68),Z2136,Z2136⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z689 78),Z4559,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5485 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3500⟩,⟨⟨Z873,(R Z4774 u76 76),Z873,Z873⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5644 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2640,Z7098,Z2640,Z2640⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4199,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5235 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z5994 u4 4) u68 68),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u121 Z2953 121)⟩,⟨⟨Z443,Z4366,Z443,Z443⟩,⟨Z1326,(R Z5358 u100 100),Z1326,Z1326⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z6776 u4 4) u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z722 7),Z4630,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5511,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u108 Z2497 108),(R (R Z6862 u4 4) u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3568⟩,⟨⟨(R u84 Z906 84),(R Z4807 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1651,(R (R Z5690 u100 100) u120 120),Z1651,Z1651⟩,⟨Z2663,Z7347,Z2663,Z2663⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,(R Z4876 u76 76),Z969,Z969⟩,⟨(R u65 Z1700 65),Z5781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2758 117),(R Z7595 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4251,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R (R Z6720 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u107 Z535 107),Z4442,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1375,(R Z5415 u120 120),Z1375,Z1375⟩,⟨Z2334,(R (R Z6801 u4 4) u68 68),Z2334,Z2334⟩,Z3375⟩,⟨⟨Z777,Z4675,Z777,Z777⟩,⟨Z1578,(R Z5578 u120 120),Z1578,Z1578⟩,⟨(R u54 Z2561 54),Z6926,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),Z5200,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1768,(R Z5836 u120 120),Z1768,Z1768⟩,⟨Z2843,(R Z7761 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z337 7),Z4291,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),(R Z5304 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2091 57),(R (R Z6740 u4 4) u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u78 Z631 78),(R Z4492 u100 100),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1425 84),(R Z5449 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2426 u43 43),(R (R Z6826 u4 4) u68 68),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3430⟩,⟨⟨(R u65 Z840 65),(R Z4721 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1597,Z5627,Z1597,Z1597⟩,⟨(R Z2612 u118 118),Z6981,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3665⟩⟩,⟨⟨⟨Z88,(R Z4025 u76 76),Z88,Z88⟩,⟨Z1082,Z5220,Z1082,Z1082⟩,⟨(R Z1897 u53 53),(R Z5867 u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u54 Z2890 54)⟩,⟨⟨(R u1 Z402 1),Z4330,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),Z5330,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6757 u4 4) u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3245⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4570,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1484,Z5493,Z1484,Z1484⟩,⟨Z2451,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2451,Z2451⟩,Z3506⟩,⟨⟨(R Z887 u20 20),(R Z4779 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1635,Z5652,Z1635,Z1635⟩,⟨Z2646,(R Z7131 u28 28),Z2646,Z2646⟩,Z3754⟩⟩,⟨⟨⟨Z247,Z4214,Z247,Z247⟩,⟨(R u7 Z1137 7),Z5242,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z6010 u4 4) u68 68),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨Z460,Z4382,Z460,Z460⟩,⟨Z1339,Z5376,Z1339,Z1339⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z6782 u4 4) u68 68),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z736 71),(R Z4639 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1544 126),(R Z5526 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2504 u110 110),(R (R Z6868 u4 4) u68 68),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3574⟩,⟨⟨Z910,(R Z4820 u76 76),Z910,Z910⟩,⟨Z1655,(R Z5697 u100 100),Z1655,Z1655⟩,⟨Z2667,Z7386,Z2667,Z2667⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),(R Z4882 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1712,Z5817,Z1712,Z1712⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7646 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4259,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z5287,Z1197,Z1197⟩,⟨Z2030,(R (R Z6726 u4 4) u68 68),Z2030,Z2030⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4457 u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6809 u4 4) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3384⟩,⟨⟨(R u78 Z788 78),(R Z4684 u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1582,Z5586,Z1582,Z1582⟩,⟨(R u54 Z2572 54),Z6947,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3990 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R Z5205 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z1808 107),Z5842,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2863 117),Z7818,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4301 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R Z5311 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R (R Z6745 u4 4) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z644,(R (R Z4501 u100 100) u120 120),Z644,Z644⟩,⟨Z1433,Z5467,Z1433,Z1433⟩,⟨Z2430,(R (R Z6831 u4 4) u68 68),Z2430,Z2430⟩,Z3443⟩,⟨⟨(R u65 Z849 65),(R Z4726 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1602,Z5632,Z1602,Z1602⟩,⟨Z2623,(R Z6995 u28 28),Z2623,Z2623⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4038 u76 76) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,Z5225,Z1103,Z1103⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5958 u4 4) u68 68),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z422 65),Z4343,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R Z5340 u100 100),Z1296,Z1296⟩,⟨(R u108 Z2166 108),(R (R Z6762 u4 4) u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3256⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4579 u120 120),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1495 u125 125),Z5498,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6853 u4 4) u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3524⟩,⟨⟨Z895,(R Z4789 u76 76),Z895,Z895⟩,⟨Z1640,(R Z5670 u100 100),Z1640,Z1640⟩,⟨Z2655,(R Z7255 u28 28),Z2655,Z2655⟩,Z3759⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4226,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1148 7),(R Z5248 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z6534 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u78 Z473 78),Z4399,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1358,(R Z5394 u120 120),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z6786 u4 4) u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3322⟩,⟨⟨(R u71 Z745 71),Z4646,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,(R Z5531 u100 100),Z1554,Z1554⟩,⟨(R u57 Z2521 57),(R (R Z6876 u4 4) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩,⟨⟨Z935,(R Z4830 u76 76),Z935,Z935⟩,⟨Z1659,(R (R Z5705 u100 100) u120 120),Z1659,Z1659⟩,⟨Z2672,(R Z7450 u28 28),Z2672,Z2672⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3907,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1009 84),(R Z4893 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1743 102),Z5823,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7691 u28 28),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),Z5292,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2048,(R (R Z6732 u4 4) u68 68),Z2048,Z2048⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z599,Z4467,Z599,Z599⟩,⟨Z1389,Z5430,Z1389,Z1389⟩,⟨Z2401,(R (R Z6815 u4 4) u68 68),Z2401,Z2401⟩,Z3390⟩,⟨⟨(R u78 Z800 78),(R Z4698 u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1586,(R Z5596 u100 100),Z1586,Z1586⟩,⟨(R Z2584 u58 58),Z6957,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3999 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1062 117),Z5209,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1824,(R Z5851 u120 120),Z1824,Z1824⟩,⟨Z2869,Z7846,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z368 71),Z4306,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1254 57),(R Z5315 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6749 u4 4) u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3211⟩,⟨⟨(R u78 Z681 78),(R Z4506 u100 100),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1447,Z5472,Z1447,Z1447⟩,⟨Z2435,(R (R Z6838 u4 4) u68 68),Z2435,Z2435⟩,Z3470⟩,⟨⟨(R u65 Z856 65),(R Z4769 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨Z2633,Z7025,Z2633,Z2633⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4046 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,Z5230,Z1110,Z1110⟩,⟨(R u102 Z1951 102),(R (R Z5978 u4 4) u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z430 65),(R Z4358 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5349 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z6771 u4 4) u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z714 7),Z4621,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),(R Z5506 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2486 108),(R (R Z6857 u4 4) u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3550⟩,⟨⟨(R u84 Z902 84),(R Z4799 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1644,(R Z5685 u100 100),Z1644,Z1644⟩,⟨Z2659,Z7326,Z2659,Z2659⟩,Z3764⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),Z4232,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1163 71),(R (R Z5255 u100 100) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z6566 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018⟩,⟨⟨(R u78 Z485 78),(R Z4412 u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1364 u28 28),(R Z5400 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R (R Z6791 u4 4) u68 68),Z2295,Z2295⟩,Z3327⟩,⟨⟨(R u71 Z751 71),Z4654,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,Z5560,Z1559,Z1559⟩,⟨(R u121 Z2541 121),Z6905,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3596⟩,⟨⟨Z943,(R Z4837 u76 76),Z943,Z943⟩,⟨(R u1 Z1672 1),Z5767,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,Z7506,Z2680,Z2680⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z950 84),(R Z4862 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1694 65),Z5777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2707 84),(R Z7529 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4244 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z5271,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),(R (R Z6717 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z514,Z4430,Z514,Z514⟩,⟨Z1372,(R Z5409 u120 120),Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6797 u4 4) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3341⟩,⟨⟨Z768,Z4666,Z768,Z768⟩,⟨Z1571,(R Z5574 u120 120),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3955,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z5195,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u102 Z1757 102),Z5830,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2831,(R Z7739 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z332 71),Z4283,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),(R Z5300 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6737 u4 4) u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z626 78),(R Z4489 u100 100),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1421,Z5441,Z1421,Z1421⟩,⟨Z2415,(R (R Z6821 u4 4) u68 68),Z2415,Z2415⟩,Z3425⟩,⟨⟨(R u1 Z823 1),Z4704,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1592,Z5616,Z1592,Z1592⟩,⟨(R Z2608 u118 118),Z6976,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4019 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5861 u120 120),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,Z2884⟩,⟨⟨(R u1 Z396 1),Z4318,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),Z5326,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2145,Z2145⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u78 Z690 78),Z4562,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1473 u61 61),Z5487,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2441,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2441,Z2441⟩,Z3501⟩,⟨⟨Z881,(R Z4776 u76 76),Z881,Z881⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5645,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z7104,Z2642,Z2642⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4203,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),Z5237,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5998 u4 4) u68 68),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R u121 Z2955 121)⟩,⟨⟨Z450,Z4367,Z450,Z450⟩,⟨Z1328,(R (R Z5360 u100 100) u120 120),Z1328,Z1328⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z6777 u4 4) u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z723 7),Z4631,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),Z5515,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2498 108),(R (R Z6864 u4 4) u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3569⟩,⟨⟨Z907,(R (R Z4810 u76 76) u120 120),Z907,Z907⟩,⟨Z1652,(R Z5693 u100 100),Z1652,Z1652⟩,⟨Z2664,(R Z7356 u28 28),Z2664,Z2664⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R Z4877 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1701 65),(R Z5786 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2761 117),(R Z7596 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4254,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨(R u71 Z2019 71),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u107 Z538 107),Z4447,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1377,(R Z5416 u120 120),Z1377,Z1377⟩,⟨Z2336,(R (R Z6803 u4 4) u68 68),Z2336,Z2336⟩,Z3378⟩,⟨⟨Z778,Z4676,Z778,Z778⟩,⟨Z1579,Z5579,Z1579,Z1579⟩,⟨Z2564,Z6929,Z2564,Z2564⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3982 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5201,Z1023,Z1023⟩,⟨Z1771,Z5837,Z1771,Z1771⟩,⟨(R Z2848 u53 53),(R Z7768 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z338 7),Z4292,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),Z5305,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2100 57),(R (R Z6741 u4 4) u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u78 Z632 78),(R Z4494 u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1427,(R (R Z5451 u100 100) u120 120),Z1427,Z1427⟩,⟨(R Z2427 u43 43),(R (R Z6827 u4 4) u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3433⟩,⟨⟨(R u65 Z843 65),(R Z4722 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1598,(R Z5629 u120 120),Z1598,Z1598⟩,⟨Z2613,(R Z6982 u28 28),Z2613,Z2613⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u54 Z1083 54),Z5221,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u102 Z1899 102),Z5868,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u54 Z2891 54)⟩,⟨⟨(R u65 Z415 65),Z4331,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5334,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6758 u4 4) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3246⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4571,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1485,Z5494,Z1485,Z1485⟩,⟨Z2454,(R (R Z6848 u4 4) u68 68),Z2454,Z2454⟩,Z3519⟩,⟨⟨(R u84 Z891 84),(R (R Z4781 u76 76) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1637,(R Z5666 u100 100),Z1637,Z1637⟩,⟨Z2647,Z7138,Z2647,Z2647⟩,Z3756⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4215,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5244 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R (R Z6018 u4 4) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z461 u14 14),Z4383,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1340,(R Z5379 u120 120),Z1340,Z1340⟩,⟨(R u107 Z2226 107),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3317⟩,⟨⟨(R u71 Z739 71),(R Z4640 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5527 u100 100),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2507,(R (R Z6869 u4 4) u68 68),Z2507,Z2507⟩,Z3575⟩,⟨⟨Z915,(R (R Z4823 u76 76) u120 120),Z915,Z915⟩,⟨Z1656,(R (R Z5699 u100 100) u120 120),Z1656,Z1656⟩,⟨Z2668,(R Z7424 u28 28),Z2668,Z2668⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1003 84),(R (R Z4886 u76 76) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1726,Z5818,Z1726,Z1726⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7647 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4262,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1202,(R Z5289 u120 120),Z1202,Z1202⟩,⟨Z2035,(R (R Z6728 u4 4) u68 68),Z2035,Z2035⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4458 u120 120),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6810 u4 4) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3385⟩,⟨⟨Z794,Z4687,Z794,Z794⟩,⟨Z1583,(R Z5592 u100 100),Z1583,Z1583⟩,⟨(R u54 Z2573 54),(R Z6949 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3994 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5206,Z1054,Z1054⟩,⟨(R Z1814 u100 100),(R Z5844 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2864 117),Z7820,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4302 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),Z5312,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R (R Z6746 u4 4) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3203 126)⟩,⟨⟨Z651,(R (R Z4502 u100 100) u120 120),Z651,Z651⟩,⟨(R u84 Z1435 84),Z5468,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2432 107),(R (R Z6832 u4 4) u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3445⟩,⟨⟨(R u65 Z851 65),(R Z4727 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1603,Z5633,Z1603,Z1603⟩,⟨Z2626,(R Z6999 u28 28),Z2626,Z2626⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4039 u76 76) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5227,Z1105,Z1105⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5962 u4 4) u68 68),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z424 65),Z4347,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5344,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2171,(R (R Z6763 u4 4) u68 68),Z2171,Z2171⟩,Z3257⟩,⟨⟨(R u7 Z707 7),Z4582,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1496 u125 125),(R Z5500 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6854 u4 4) u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3545⟩,⟨⟨Z897,(R Z4793 u76 76),Z897,Z897⟩,⟨Z1641,(R Z5681 u100 100),Z1641,Z1641⟩,⟨Z2656,Z7295,Z2656,Z2656⟩,Z3760⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),Z4227,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1149 7),(R Z5250 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),(R Z6550 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z476,Z4403,Z476,Z476⟩,⟨Z1361,Z5396,Z1361,Z1361⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z6787 u4 4) u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3323⟩,⟨⟨(R u71 Z746 71),Z4647,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1555,Z5545,Z1555,Z1555⟩,⟨(R u57 Z2522 57),(R (R Z6877 u4 4) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3591⟩,⟨⟨(R Z938 u20 20),(R Z4831 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1663 1),(R (R Z5706 u100 100) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,Z7459,Z2674,Z2674⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1011 84),(R (R Z4895 u76 76) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z1744 102),(R Z5825 u120 120),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7695 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4268 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),(R Z5295 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2049,(R (R Z6733 u4 4) u68 68),Z2049,Z2049⟩,Z3071⟩,⟨⟨Z615,(R Z4474 u100 100),Z615,Z615⟩,⟨Z1390,(R Z5431 u100 100),Z1390,Z1390⟩,⟨Z2403,(R (R Z6816 u4 4) u68 68),Z2403,Z2403⟩,Z3413⟩,⟨⟨Z804,(R Z4699 u120 120),Z804,Z804⟩,⟨Z1588,(R Z5597 u100 100),Z1588,Z1588⟩,⟨Z2589,Z6958,Z2589,Z2589⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4002 u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1064 117),(R Z5210 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1830,(R Z5854 u120 120),Z1830,Z1830⟩,(R Z2876 u120 120)⟩,⟨⟨(R u71 Z369 71),Z4310,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),Z5317,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6750 u4 4) u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3231⟩,⟨⟨(R u78 Z683 78),(R Z4508 u100 100),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5481,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2437,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2437,Z2437⟩,Z3471⟩,⟨⟨Z859,(R Z4770 u76 76),Z859,Z859⟩,⟨Z1614,(R Z5640 u120 120),Z1614,Z1614⟩,⟨Z2634,Z7026,Z2634,Z2634⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R Z5232 u120 120),Z1116,Z1116⟩,⟨(R u102 Z1954 102),(R (R Z5982 u4 4) u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z431 65),(R Z4359 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1316,Z5351,Z1316,Z1316⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z6772 u4 4) u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z716 7),Z4623,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1530 126),(R Z5507 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2487 108),(R (R Z6858 u4 4) u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3563⟩,⟨⟨(R u84 Z903 84),(R Z4800 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1646,(R Z5686 u100 100),Z1646,Z1646⟩,⟨Z2660,Z7332,Z2660,Z2660⟩,Z3776⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4235,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1165 71),(R Z5256 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R (R Z6713 u4 4) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z486,Z4414,Z486,Z486⟩,⟨(R Z1365 u28 28),Z5403,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,(R (R Z6792 u4 4) u68 68),Z2308,Z2308⟩,Z3328⟩,⟨⟨Z754,Z4655,Z754,Z754⟩,⟨Z1560,(R Z5563 u120 120),Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z6911,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨(R u84 Z944 84),(R (R Z4843 u76 76) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1674 1),Z5768,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2683,Z7510,Z2683,Z2683⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32034 ok32034)
