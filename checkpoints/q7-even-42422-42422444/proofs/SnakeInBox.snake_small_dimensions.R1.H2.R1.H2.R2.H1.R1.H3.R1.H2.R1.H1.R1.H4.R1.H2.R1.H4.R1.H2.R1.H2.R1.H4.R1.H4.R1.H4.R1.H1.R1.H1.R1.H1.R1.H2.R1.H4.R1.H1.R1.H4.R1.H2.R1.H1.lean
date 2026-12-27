import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s34724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 972888582535184458) (lf 57349)) (node (lf 1297071879269629968) (lf 1117012563684425818) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 9445602264933595545776) (lf 954868682575216704) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025195727) (lf 101164197412872) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1138699) (lf 3424615) (lf 1138699) (lf 1138699)) (node (lf 7046832167) (lf 7527172396562072010796) (lf 7046832167) (lf 7046832167)) (node (lf 15503794375) (lf 8486529211176512684116) (lf 15503794375) (lf 15503794375)) (node (lf 1108012517094375590) (lf 7453178241490100633620) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456905) (lf 102258474123275) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 954875276826345524) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 1103486372243030036) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 8191210137324945391642) (lf 991349) (lf 991349))) (node (node (lf 972878685320429716) (lf 102263037575179) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711688377) (lf 1117015865104990262) (lf 16711688377) (lf 16711688377)) (node (lf 999917878626533526) (lf 134703328591940) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3547567) (lf 7453277330577507614758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3457347) (lf 972885277557784644) (lf 1597573)) (node (lf 2885984291) (lf 125352782102539) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 8043699260418551283784) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683))) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 954857687458938924) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120437257) (lf 1035953273654001764) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973761226) (lf 891794097059708948) (lf 15973761226) (lf 15973761226))) (node (node (lf 1220629) (lf 125351036878859) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 1117012562409111604) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 909811794976522266) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 7453277327278972731424) (lf 2023655) (lf 2023655))) (node (node (lf 14698373275) (lf 1035933474257109003) (lf 14698373275) (lf 14698373275)) (node (lf 846779546229620890) (lf 7822320309438543102010) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16711885001) (lf 666607517010395144) (lf 16711885001) (lf 16711885001)) (node (lf 3260687) (lf 7969885243834116915238) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 918828887084269612) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681115943860034904068) (lf 1117015866312949832) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139264549) (lf 8781316788803793485836) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (node (lf 11068262641749675245580) (lf 900819985864507444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1663051) (lf 1103472077786349576) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7453232285785140805654) (lf 16040911055) (lf 16040911055))) (node (node (lf 1252030385236402182) (lf 954863182198259723) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12550824083) (lf 1008908583326662710) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 1103489671851704356) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 828755800930730020) (lf 1007725) (lf 1007725))) (node (node (lf 846764701211852940) (lf 1117002666804314119) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 96111964126363120197550110) (lf 954865384040333370) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584816600607743361050) (lf 7305631303900850290696) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244315) (lf 8191237167718802685994) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7084387488397454164012) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 1026943874033811532) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 7969786150348663422988) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7600842271574581133446) (lf 981879282806915079) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580074636) (lf 102263037575220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921869) (lf 1103473177566429196) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 999881587628425238) (lf 1007667) (lf 1007667))) (node (node (lf 14563942551) (lf 918836583665713163) (lf 14563942551) (lf 14563942551)) (node (lf 101717107859607) (lf 8412616117599299239990) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 1103489672657010736) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544365527102) (lf 7305766427282834440228) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375858207) (lf 112159515197516) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 8043681241621995257920) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305051) (lf 747672310303211528) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 909823887121399856) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548869) (lf 3440955) (lf 12348883024) (lf 548869)) (node (lf 12953329823) (lf 125359359058020) (lf 12953329823) (lf 12953329823)) (node (lf 9445602263833815416992) (lf 9150566950839874437184) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 14967070879) (lf 882780299124572168) (lf 14967070879) (lf 14967070879))) (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 7046733833) (lf 9150485875051465343020) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453701) (lf 1035944470984310868) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274597) (lf 7231862348601457147924) (lf 7047274597) (lf 7047274597))) (node (node (lf 1543675923) (lf 109960223064116) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1035940071326974004) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 1103466581167652886) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 909811794104107034) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 918839882200645643) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1026920779055136822) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568218308758) (lf 16442523728) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3162439) (lf 108858631127110) (lf 1597575)) (node (lf 11208532131) (lf 1117019159478976523) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 918844283602698312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 6124985642184786214924) (lf 6913024067) (lf 6913024067))) (node (node (lf 11610988677) (lf 3187075) (lf 11610988677) (lf 11610988677)) (node (lf 12550791339) (lf 9150566939844758159404) (lf 12550791339) (lf 12550791339)) (node (lf 57730333810761) (lf 126458870612070) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857051963562) (lf 972858890352525332) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1243039678052057092) (lf 126453166161972) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466419) (lf 136354475212852) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1103472079396962336) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 855771897110446112) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8043618172539877081226) (lf 1116998270033264704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548475) (lf 900822188511789114) (lf 1548475) (lf 1548475)) (node (lf 15101272277) (lf 828744803935240200) (lf 15101272277) (lf 15101272277)) (node (lf 3195157) (lf 909818391173873702) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (node (lf 3557072901) (lf 1026915279751774252) (lf 3557072901) (lf 3557072901)) (node (lf 117111747289283) (lf 1026930674659786824) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 7453178237092054122508) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1302673) (lf 15033491467) (lf 1302673) (lf 1302673)) (node (lf 11068532859376786243596) (lf 123157516566580) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12175256455500754599946) (lf 1103486371437723656) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248936113) (lf 7231916392896497319958) (lf 17248936113) (lf 17248936113))) (node (node (lf 1237139) (lf 123157517262902) (lf 1237139) (lf 1237139)) (node (lf 11363716796102272647188) (lf 7379562420672666271798) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 102762974726248130400632900) (lf 1103500666968145956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711434936395595868) (lf 7010555471708161441828) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 990895282450497676) (lf 109960223506504) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115691372719) (lf 9150566947541339553850) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066955) (lf 6125057697579801018376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 909820590197129258) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8043618180232095678508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 9150611993433217990732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 101164465848332) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 1026915279751708679) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 981890277923356724) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939109294114947140) (lf 1103492968776024076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111830139851395718072385586) (lf 7453223280784909303834) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805747849) (lf 123157785665594) (lf 10805747849) (lf 10805747849)) (node (lf 105015642742935) (lf 8412634131997808754742) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967054535) (lf 134703329247300) (lf 14967054535) (lf 14967054535)) (node (lf 2105569) (lf 891802893152731172) (lf 2105569) (lf 2105569))) (node (node (lf 14966595743) (lf 1026937272333533268) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421857) (lf 900825487046672448) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305045) (lf 7010528434717234380808) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 96764003221552) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3244351) (lf 909831583702794302) (lf 286739)) (node (lf 12953329809) (lf 136354475335800) (lf 12953329809) (lf 12953329809)) (node (lf 5033746499) (lf 1117015865776078912) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 7969885227341442498568) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1663115) (lf 3359091) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 1008918478260371500) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1117015867520909402) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 765693307493105684) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 116553870114823) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 123159530078260) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893198023) (lf 134702523662358) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7231862355198526914592) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404368998033136959498) (lf 123158187737095) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11585104749883086422042) (lf 7379562422871689527354) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 189124053770312) (lf 7010393326728413020168) (lf 189124053770312) (lf 189124053770312)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1071965570348154950) (lf 1335443)) (node (lf 11476983971) (lf 126453166358630) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 9150539933640156676168) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 1117015864433901612) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125765) (lf 1117018060370149476) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639370194458083372) (lf 7453205264187376533526) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1220741) (lf 9060728884) (lf 1220741) (lf 1220741)) (node (lf 3557187603) (lf 125352782102580) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 134700912476192) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284696) (lf 909815092638990368) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094669) (lf 981894679258415176) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 8412634134196832010298) (lf 1564735) (lf 1564735)) (node (lf 16711950553) (lf 7969669054559328321544) (lf 16711950553) (lf 16711950553)) (node (lf 3162391) (lf 7010555475006696325162) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 7084369473998944649260) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 1008922878454431820) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304034852) (lf 7010501415318493364236) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433739) (lf 819749693805658123) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 900822184887795764) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 1103500665089097736) (lf 13758980291) (lf 13758980291)) (node (lf 17181819056) (lf 101165136936982) (lf 17181819056) (lf 17181819056))) (node (node (lf 12282159251) (lf 1035927979182309430) (lf 12282159251) (lf 12282159251)) (node (lf 11437260579116744491030) (lf 1008911881861595190) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400518164) (lf 134702523793446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007261) (lf 8191147092427720228900) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 123158993141767) (lf 2214846487) (lf 2214846487)) (node (lf 7084410014100092207262) (lf 1117015865373425722) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867162) (lf 7305649318299359805448) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326241) (lf 909828291610361904) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 837764097147093036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151012419) (lf 1008926177526235220) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143526567) (lf 8191264172823892541452) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957257) (lf 1035922481624170540) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1116998268757737524) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 134699570495500) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 7305658335394219212826) (lf 2007219) (lf 2007219))) (node (node (lf 14563844233) (lf 1035930177937129530) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564253847) (lf 134704671424600) (lf 14564253847) (lf 14564253847)) (node (lf 3195139) (lf 8191327236412815376420) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 1117009264881107028) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 8412634137495366893632) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810645) (lf 7453277314084833198088) (lf 1810645) (lf 1810645)) (node (lf 3375413) (lf 104465953325118) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 972881980096708670) (lf 1106053)) (node (lf 15101075617) (lf 1035953265466703883) (lf 15101075617) (lf 15101075617)) (node (lf 13624713411) (lf 1026926276613275712) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397716005191840) (lf 972852292208951304) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10994466657705893576714) (lf 1008922876306948140) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964745) (lf 1026940570264436826) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040878283) (lf 909828289731313684) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161207443) (lf 15033491508) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 116556688949300) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 1103472078994309146) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 7453232291282698944544) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550660251) (lf 1026926274868150279) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 1008911882130030650) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777877) (lf 630578721601978376) (lf 1777877) (lf 1777877)) (node (lf 3326221) (lf 7453340380972290916390) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3244363) (lf 130849266532432) (lf 1089541)) (node (lf 15235113123) (lf 819749693805723692) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 9150566955237920948296) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 666609716033650700) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 3539325) (lf 647185) (lf 647185)) (node (lf 59926403964965) (lf 1026915281496997932) (lf 59926403964965) (lf 59926403964965)) (node (lf 118760746303684) (lf 1103463281693196296) (lf 118760746303684) (lf 118760746303684)) (node (lf 1648378493358686254) (lf 7453223278585886048278) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1237015) (lf 837769595577647158) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 7379535399074901999670) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 1103475378200330276) (lf 1728707) (lf 1728707)) (node (lf 1153058410180837560) (lf 7305658340891777351716) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12684894357) (lf 123158725222472) (lf 12684894357) (lf 12684894357)) (node (lf 69823350956079) (lf 1008922877246472250) (lf 69823350956079) (lf 69823350956079)) (node (lf 51133398278171) (lf 7010456377123196321800) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293463) (lf 909828291207708714) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3227993) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 1008906383632285740) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 1008926176989364300) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 7010528436916257636364) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695879) (lf 864785695783780396) (lf 1695879) (lf 1695879)) (node (lf 846773498580123812) (lf 123157785034804) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698504387) (lf 1103464381473275916) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 909809593470238742) (lf 974931) (lf 974931))) (node (node (lf 12416376981) (lf 864793392096739386) (lf 12416376981) (lf 12416376981)) (node (lf 11437512784544503480342) (lf 7527172402059630149686) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406084) (lf 134701315325990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 909828290805055524) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 1026932874555457612) (lf 4228112411) (lf 4228112411)) (node (lf 864796144030826654) (lf 1026922978078392378) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810525) (lf 828753600028393480) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 882802289357127728) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288653861) (lf 1008911881190506540) (lf 3288653861) (lf 3288653861)) (node (lf 12027736546106338197510) (lf 1026943874570682452) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 8191327223218675843084) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940489) (lf 94567329153068) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 123158724673588) (lf 11879702699) (lf 11879702699)) (node (lf 990904631520952460) (lf 1103472078591655956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 7453277323980437848090) (lf 1859795) (lf 1859795))) (node (node (lf 14564139169) (lf 1116994971229945914) (lf 14564139169) (lf 14564139169)) (node (lf 9076653868811560468630) (lf 9150566945342316298294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14966907031) (lf 1103500668712976446) (lf 14966907031) (lf 14966907031)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 123159933182042) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 1008922877649125440) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825364451359) (lf 891813890416492552) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506485) (lf 108863999836230) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 999910180299456586) (lf 90117)) (node (lf 1319071) (lf 119855223881739) (lf 1319071) (lf 1319071)) (node (lf 9445602264933595545760) (lf 1008926176184057920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025195679) (lf 7453340364479616499720) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 7046750217) (lf 7822320301741961707564) (lf 7046750217) (lf 7046750217)) (node (lf 15503843527) (lf 9150611997831264501844) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 693635713455046676) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 102263909990452) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 981896874993221684) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 134700107169812) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 891797395594592282) (lf 958565) (lf 958565))) (node (node (lf 972878684649324680) (lf 102263910547514) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 136352328261814) (lf 123157517156406) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568621060246) (lf 134703462613062) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3383707) (lf 792724800862027814) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138823) (lf 3178821) (lf 972885278631592004) (lf 1138823)) (node (lf 2886000675) (lf 125353654730852) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1008918480139419720) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483))) (node (node (lf 11611021453) (lf 3473785) (lf 11611021453) (lf 11611021453)) (node (lf 11611234467) (lf 1008926174841880620) (lf 11611234467) (lf 11611234467)) (node (lf 57730333745221) (lf 1117018066946818148) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973761194) (lf 909808493958610964) (lf 15973761194) (lf 15973761194))) (node (node (lf 46732801122323) (lf 125353654517812) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 119855223881780) (lf 11879686289) (lf 11879686289)) (node (lf 1513254010252525584) (lf 1103492969715548186) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16577781943) (lf 909828290536620064) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194820755) (lf 1035933476740448320) (lf 120407194820755) (lf 120407194820755)) (node (lf 855786745484361882) (lf 1008916280176607290) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777865) (lf 7969660047360073564168) (lf 1777865) (lf 1777865)) (node (lf 3293455) (lf 891803992664358950) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 954857684640104492) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342723) (lf 123158725115976) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930430971941) (lf 7453160222693544607756) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532859376786292772) (lf 918834384642424884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 50033081294923) (lf 1103473177297993736) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 7231889371298733047830) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856606773254) (lf 981884780365135883) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 837769598262853778) (lf 8412553067204515938358) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133264076869) (lf 1103490771363348516) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007709) (lf 7010528450110397169700) (lf 1007709) (lf 1007709))) (node (node (lf 990879889287708812) (lf 1117002667811340360) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115691405495) (lf 1008926175781404730) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825607806998102042) (lf 7453205256490795139080) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277083) (lf 891806191687614506) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691372583) (lf 7379535393577343860780) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167502018) (lf 1035951073288568908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 855785093665898508) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 981879282806915083) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 900825483422728244) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1103475376589717516) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 7453205266386399789082) (lf 811091) (lf 811091))) (node (node (lf 12416376969) (lf 954865381221548043) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669479) (lf 9150485880549023481910) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967054547) (lf 1103500667773452336) (lf 14967054547) (lf 14967054547)) (node (lf 2105593) (lf 7453340379872779288612) (lf 2105593) (lf 2105593))) (node (node (lf 10805829787) (lf 981901273039798283) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 1008916280579260480) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853205) (lf 7969741112153366380552) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 8191264192615101841456) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 118759604682840) (lf 155659)) (node (lf 1319057) (lf 125359359090788) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 981890280339488832) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 7969876220142187741192) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1155211) (lf 3309935) (lf 1155211) (lf 1155211)) (node (lf 7046832137) (lf 900814491930394668) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964805) (lf 1117009264277127252) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 828753600833699860) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 112155286732807) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 1117004865827602484) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1103469879702585366) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 972862188887408666) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 954868679756480523) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909034) (lf 9150620988537844842550) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777753) (lf 134704670769240) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 909828290939273254) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3211591) (lf 8191327255104513048646) (lf 1204363)) (node (lf 11476967587) (lf 1117019160754192486) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1008922878185996360) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 6272559594774731063308) (lf 6913024035) (lf 6913024035))) (node (node (lf 13758472325) (lf 3219847) (lf 13758472325) (lf 13758472325)) (node (lf 12550758563) (lf 981879285223211052) (lf 12550758563) (lf 12550758563)) (node (lf 48933703852041) (lf 136354475262072) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 7010456384819777716246) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220755) (lf 136348502523956) (lf 1220755) (lf 1220755)) (node (lf 3691421747) (lf 15033417780) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1103473178908606496) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 891800692518862880) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805797013) (lf 105561572507659) (lf 10805797013) (lf 10805797013)) (node (lf 12953559213) (lf 7822338323837052616762) (lf 12953559213) (lf 12953559213)) (node (lf 136903762026697) (lf 7305586267904576503816) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227925) (lf 8781559997477323096102) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (node (lf 6778429477) (lf 1116987273641361452) (lf 6778429477) (lf 6778429477)) (node (lf 125907840311491) (lf 9150620998433449492552) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 7969687071156861091852) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1433745) (lf 136348770959367) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 1026920777309929524) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 1103489669972656136) (lf 120410416455883) (lf 120410416455883)) (node (lf 2097390) (lf 7453277321781414592534) (lf 2097390) (lf 2097390))) (node (node (lf 12282224791) (lf 1026920777309929483) (lf 12282224791) (lf 12282224791)) (node (lf 1387172460461588500) (lf 7527136373262611120182) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762974726248130400632852) (lf 1103503965503078436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105589) (lf 7305703376888051138596) (lf 2105589) (lf 2105589))) (node (node (lf 990895282853150860) (lf 109960491941960) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115691372703) (lf 981886981804605498) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245001371) (lf 6493992579054663139336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 8781559999676346351658) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3244383) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 1008908582655574060) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 1026932873683042380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 7453340366678639755276) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 123158187737140) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939107644646129676) (lf 134699570298892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023669) (lf 6272640667264605274138) (lf 2023669) (lf 2023669))) (node (node (lf 12416458901) (lf 123157785698362) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322663) (lf 9150503894947532996662) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577716441) (lf 134703463465030) (lf 16577716441) (lf 16577716441)) (node (lf 2105537) (lf 909817291662245924) (lf 2105537) (lf 2105537))) (node (node (lf 10671579287) (lf 1026937269984591883) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 7822338327135587500096) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 7453250292487068925960) (lf 15101305037) (lf 15101305037)) (node (lf 3440941) (lf 972874283515314224) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 909831585313407038) (lf 548883)) (node (lf 15100813457) (lf 136354475212811) (lf 15100813457) (lf 15100813457)) (node (lf 5570617411) (lf 123158188245056) (lf 5570617411) (lf 5570617411)) (node (lf 141302345490593) (lf 891787499989942280) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 8412634126500250615852) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874311) (lf 123159933075546) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032805) (lf 7231916391796985692180) (lf 8121032805) (lf 8121032805))) (node (node (lf 12013707411) (lf 116553870114827) (lf 12013707411) (lf 12013707411)) (node (lf 4362477613) (lf 1026937269984591924) (lf 4362477613) (lf 4362477613)) (node (lf 14966972619) (lf 1103500666028621846) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7453223284083444187168) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404369013426299748362) (lf 123158188318784) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 103916399583387) (lf 7527136375461634375738) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272277) (lf 7453115184498247565320) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 101166210678822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342663) (lf 111057654382666) (lf 1597587)) (node (lf 12013854883) (lf 136348502573176) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 954873080621727816) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603))) (node (node (lf 139275) (lf 3441021) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 123156846067756) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 1117019159881777254) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 6493992586751244533782) (lf 1957999) (lf 1957999))) (node (node (lf 1745045) (lf 8456142859) (lf 1745045) (lf 1745045)) (node (lf 3959873587) (lf 1117019159478976564) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1103500666699710496) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 87967910199328) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684845205) (lf 123158724673543) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244535) (lf 9150503897146556252218) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885001) (lf 675614717875765256) (lf 16711885001) (lf 16711885001)) (node (lf 3211543) (lf 7453277332776530870314) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 7379517379178834346028) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 8412670172889455689804) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909316706469) (lf 7969732107153134878732) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 837764092583575563) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 918836583665713204) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 1103503963624030216) (lf 14698520779) (lf 14698520779)) (node (lf 2097328) (lf 7453340372176197894166) (lf 2097328) (lf 2097328))) (node (node (lf 12282224791) (lf 1116992772206690358) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 8412580088802280210486) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237829) (lf 1103489671985922086) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 792723701350400036) (lf 2007229) (lf 2007229))) (node (node (lf 4228128799) (lf 123158993141771) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299327662) (lf 123157785591866) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 999920078253801626) (lf 738665112659066888) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211559) (lf 972878686393663536) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 7527136367765052981292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027628456416746422278) (lf 8412697198885266473044) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 127008828350631) (lf 909804097522712588) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288604689) (lf 1116987273641295879) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 918844280247222324) (lf 4228243495) (lf 4228243495)) (node (lf 120960038027460) (lf 1103464382010146836) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023651) (lf 7453232287984164061210) (lf 2023651) (lf 2023651))) (node (node (lf 14564139157) (lf 1035930175722176523) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925142) (lf 954863185017077814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005383) (lf 134705074077790) (lf 14967005383) (lf 14967005383)) (node (lf 3227907) (lf 972867686445547556) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 1117009263874179083) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 9150503900445091135552) (lf 141300197744801) (lf 141300197744801)) (node (lf 1810637) (lf 792708308187611144) (lf 1810637) (lf 1810637)) (node (lf 3391797) (lf 104465953521726) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 7969885260326791331908) (lf 1138821)) (node (lf 123708011454609) (lf 1035953267949748324) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 9150620994035402981440) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564941984) (lf 74773770665992) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9887797105876965343236) (lf 3375481) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994520702001000833034) (lf 8412670155297269645356) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 57729259986953) (lf 9150621008329054142554) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878251) (lf 7453340371076686266388) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013756563) (lf 15032811531) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 123159932780596) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 1103473178505953306) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 7231889376796291186720) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698143899) (lf 1026926274868150283) (lf 14698143899) (lf 14698143899)) (node (lf 855787295844221098) (lf 8412580091001303466042) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101272265) (lf 6124985639985762959368) (lf 15101272265) (lf 15101272265)) (node (lf 3162383) (lf 8191210143922015158310) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3342667) (lf 1071975465952804952) (lf 872488965)) (node (lf 8338730055520019054755) (lf 837764092583641132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021381) (lf 981894678385999944) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859779) (lf 7969660049559096819724) (lf 1859779) (lf 1859779))) (node (node (lf 385035) (lf 3359103) (lf 385035) (lf 385035)) (node (lf 59926403964941) (lf 9150620983040286703660) (lf 59926403964941) (lf 59926403964941)) (node (lf 972888033719779464) (lf 1103464381204840456) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958119) (lf 7969732112650693017622) (lf 1958119) (lf 1958119))) (node (node (lf 10256632915856606773254) (lf 864791193073483830) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 7527109351664846848054) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 134702523777060) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 7453232293481722200100) (lf 1040507) (lf 1040507))) (node (node (lf 12684894349) (lf 1026930675263766600) (lf 12684894349) (lf 12684894349)) (node (lf 69823350956063) (lf 8412670162993851039802) (lf 69823350956063) (lf 69823350956063)) (node (lf 52232909905947) (lf 7453178234893030866952) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326231) (lf 101166479114282) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 125355399856260) (lf 8412535047308448284716) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377247941) (lf 8412697194487219961932) (lf 125908377247941) (lf 125908377247941)) (node (lf 134155788124324) (lf 7969759128750899150860) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1433759) (lf 900814492534374444) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 1026922976333217844) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 1103466580496564236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 909809595080851478) (lf 974899) (lf 974899))) (node (node (lf 14563860629) (lf 864793387331960843) (lf 14563860629) (lf 14563860629)) (node (lf 101717107957927) (lf 7822320307239519846454) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 134702523826218) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529118) (lf 101166076264484) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596059) (lf 1035940071326973963) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 9150620990736868098106) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869909) (lf 7010510420318724866056) (lf 6241869909) (lf 6241869909)) (node (lf 3457321) (lf 8191237171017337569328) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13490004101) (lf 3506533) (lf 13490004101) (lf 13490004101)) (node (lf 2617548809) (lf 8412580083304722071596) (lf 2617548809) (lf 2617548809)) (node (lf 13490512067) (lf 1035951073825439828) (lf 13490512067) (lf 13490512067)) (node (lf 135805189808295) (lf 972854492306014220) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715085) (lf 100064618266676) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 1026930672914726964) (lf 11879702695) (lf 11879702695)) (node (lf 120960037978252) (lf 1103473178103300116) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859763) (lf 909828290133966874) (lf 1859763) (lf 1859763))) (node (node (lf 14564139145) (lf 1116994970222805003) (lf 14564139145) (lf 14564139145)) (node (lf 12953526455) (lf 981884782781349942) (lf 12953526455) (lf 12953526455)) (node (lf 16577716375) (lf 134702925938750) (lf 16577716375) (lf 16577716375)) (node (lf 3326211) (lf 8191120071929467584550) (lf 3326211) (lf 3326211))) (node (node (lf 1297071879269629968) (lf 1026940568519524363) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 141300197695665) (lf 8412670166292385923136) (lf 141300197695665) (lf 141300197695665)) (node (lf 1576312102422429726) (lf 909828288926007304) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3522869) (lf 108864000032838) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 111063023288394) (lf 155653)) (node (lf 12953329823) (lf 119856096591962) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933595480224) (lf 8412697187890150195264) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321375) (lf 7969849198544423469064) (lf 15101321375) (lf 15101321375))) (node (node (lf 221195) (lf 3539303) (lf 221195) (lf 221195)) (node (lf 3288637449) (lf 1008916279237083180) (lf 3288637449) (lf 3288637449)) (node (lf 8486430125394151096454) (lf 1026937271729553492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 7453205263087864905748) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 792721505079361672) (lf 105562176487476) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452267) (lf 123158993141812) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 1103500665894404116) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 909811792493494298) (lf 958549) (lf 958549))) (node (node (lf 972878685320429704) (lf 900825483422728199) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1531963) (lf 8486529194683838267446) (lf 1531963) (lf 1531963)) (node (lf 1108004269683425430) (lf 134703462809670) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3178761) (lf 855785095410728998) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3227973) (lf 909835983359918150) (lf 1204359)) (node (lf 3422871587) (lf 1117019159478976519) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 8412634141893413404744) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 5903624713299868942348) (lf 6778806339) (lf 6778806339))) (node (node (lf 13758505101) (lf 3506553) (lf 13758505101) (lf 13758505101)) (node (lf 12550774955) (lf 8412697176895033917484) (lf 12550774955) (lf 12550774955)) (node (lf 48933166948361) (lf 125359358984292) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973564586) (lf 909808495569223700) (lf 15973564586) (lf 15973564586))) (node (node (lf 46732801122309) (lf 126452897726516) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 125359358771252) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010252492816) (lf 909811795379175450) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023607) (lf 101165808025632) (lf 2023607) (lf 2023607))) (node (node (lf 120409073901723) (lf 1116998269764829248) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559227) (lf 8412616119798322495546) (lf 12953559227) (lf 12953559227)) (node (lf 2040025) (lf 8191020976244990836744) (lf 2040025) (lf 2040025)) (node (lf 3326223) (lf 909818389563260966) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 3557138469) (lf 981879282806980652) (lf 3557138469) (lf 3557138469)) (node (lf 117111478853827) (lf 8486529204579442917448) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 675616916899020812) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187979) (lf 109960223064075) (lf 1187979) (lf 1187979)) (node (lf 11068532859376786292748) (lf 954863182198259764) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 50032947060803) (lf 1103475376321282056) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911055) (lf 7453250300183650320406) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546515) (lf 981884783653765174) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460461703204) (lf 8486340043499488362550) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133264076821) (lf 1103492970386636836) (lf 51133264076821) (lf 51133264076821)) (node (lf 958573) (lf 7969759141945038684196) (lf 958573) (lf 958573))) (node (node (lf 990895282853200020) (lf 1117002666804314123) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 106115691405487) (lf 8412697184591615311930) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610379350219) (lf 720650712538939400) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293467) (lf 909820588586516522) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 6912663591) (lf 7527109346167288709164) (lf 6912663591) (lf 6912663591)) (node (lf 7822338331541218279556) (lf 1117015866581385292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 909828289194442764) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140957193) (lf 123156846141484) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 918839882200645684) (lf 3288719403) (lf 3288719403)) (node (lf 59928551710733) (lf 134702523580428) (lf 59928551710733) (lf 59928551710733)) (node (lf 811059) (lf 828752501724708890) (lf 811059) (lf 811059))) (node (node (lf 14563860617) (lf 981886979388424203) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841239) (lf 900819989488533558) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564352199) (lf 134701986414640) (lf 14564352199) (lf 14564352199)) (node (lf 17249018081) (lf 882795692287361060) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829783) (lf 123159530496084) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 8412616123096857378880) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853197) (lf 747672311913824264) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 909823888732012592) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 7969876249829001691198) (lf 286731)) (node (lf 1581217) (lf 126458870685798) (lf 1581217) (lf 1581217)) (node (lf 4765294659) (lf 1026943873228505152) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 882780300735184904) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 1333122667527847972) (lf 7822338316140471222316) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729259987013) (lf 1026943874973335642) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 7453232284685629177876) (lf 8121032807) (lf 8121032807))) (node (node (lf 5570207763) (lf 112155286732811) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 112158642372660) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1103472078725873686) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 6493992592248802672672) (lf 2007253) (lf 2007253))) (node (node (lf 50031738707987) (lf 954868683447631936) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909018) (lf 1035927978309894198) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865737) (lf 5460866824533992112136) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 101166210482214) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3227975) (lf 972886378143219782) (lf 1335435)) (node (lf 12013838499) (lf 126452897923174) (lf 12013838499) (lf 12013838499)) (node (lf 46734143692867) (lf 8412670170690432434248) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504023779) (lf 6493920523659648335884) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 1026943871886327852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874249) (lf 9150621013826612281444) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 7453178242589612261398) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295408787) (lf 136347495333899) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 1035953265466703924) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 134702523744288) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583256) (lf 891800694129475616) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805797005) (lf 954873081225707592) (lf 10805797005) (lf 10805797005)) (node (lf 1581245) (lf 8043699252721969889338) (lf 1581245) (lf 1581245)) (node (lf 14564368585) (lf 7453160220494521352200) (lf 14564368585) (lf 14564368585)) (node (lf 3277077) (lf 91266445082662) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 94566456131628) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 1035937873914544200) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678058756990325784612) (lf 7453205258689818394636) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1695889) (lf 94561490010123) (lf 1695889) (lf 1695889)) (node (lf 103915728511147) (lf 1116992771199516724) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 1103490769484300296) (lf 13893214411) (lf 13893214411)) (node (lf 17181819056) (lf 792716004769005590) (lf 17181819056) (lf 17181819056))) (node (node (lf 1302679) (lf 1035927978913873974) (lf 1302679) (lf 1302679)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 134701181108260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105565) (lf 792723699739787300) (lf 2105565) (lf 2105565))) (node (node (lf 1302559) (lf 954875276826345483) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 1026943872825851962) (lf 105015911309487) (lf 105015911309487)) (node (lf 120410684874907) (lf 828752500516749320) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 93465468338218) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 8412553061706957799468) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167501956) (lf 9150621000632472748108) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214755541699262988326) (lf 7969849200743446724620) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2214731785) (lf 1026915282369413164) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1026926274868150324) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 1103500665357533196) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 828753601236353050) (lf 2007267) (lf 2007267))) (node (node (lf 14563942549) (lf 1026922976333217803) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322647) (lf 1008922876978036790) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967054487) (lf 134703731900490) (lf 14967054487) (lf 14967054487)) (node (lf 17248821441) (lf 972867685371740196) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819095707) (lf 1026937272601968724) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 8043699256020504772672) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843421) (lf 7969759126551875895304) (lf 1843421) (lf 1843421)) (node (lf 3457325) (lf 891817192172601406) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 8781560010671462629438) (lf 548899)) (node (lf 15101075617) (lf 15033491582) (lf 15101075617) (lf 15101075617)) (node (lf 97322144410151951708749891) (lf 8486529200181396406336) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1153045214564942040) (lf 909801896888844296) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217707533) (lf 3424627) (lf 42334217707533) (lf 42334217707533)) (node (lf 32438613270563) (lf 9150503889449974857772) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120453641) (lf 8486529214475047567450) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258185) (lf 7453277320681902964756) (lf 7047258185) (lf 7047258185))) (node (node (lf 14161191059) (lf 119852807651339) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 1035944469373550644) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 134700241584150) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 7969732118148251156512) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590957989897410068490) (lf 123158187737099) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 7822284280641524072506) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 630578719991365640) (lf 14564368585) (lf 14564368585)) (node (lf 3260685) (lf 1071957877524906022) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3162443) (lf 972888577166475338) (lf 1597603)) (node (lf 15235080355) (lf 136347898544139) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1008926176720928840) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 7305577262904345001996) (lf 1892579) (lf 1892579))) (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (node (lf 59926672416811) (lf 8486529189186280128556) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502125705) (lf 134703328747588) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438291535) (lf 828752501456273430) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295408773) (lf 837769595309211702) (lf 14295408773) (lf 14295408773)) (node (lf 3959840803) (lf 126452293746740) (lf 3959840803) (lf 3959840803)) (node (lf 14295916691) (lf 134700912672800) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812229816) (lf 6494001601647080685604) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684845197) (lf 123158725189704) (lf 12684845197) (lf 12684845197)) (node (lf 69823350956091) (lf 918836587021303866) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794139) (lf 6125012661583527231496) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 7969786166841337839658) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 7527091331768779194412) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377215173) (lf 9150539935839179931724) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370116) (lf 828753600296828940) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1302663) (lf 837764098019508268) (lf 1302663) (lf 1302663)) (node (lf 103915728511141) (lf 954865381221548084) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 134699302060040) (lf 13893198019) (lf 13893198019)) (node (lf 1007735) (lf 8191210135125922136086) (lf 1007735) (lf 1007735))) (node (node (lf 10805764245) (lf 1116992772475125814) (lf 10805764245) (lf 10805764245)) (node (lf 11437512784544503578646) (lf 9150449851752004452406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 1103492970520854566) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 855785095276511268) (lf 1810621) (lf 1810621))) (node (node (lf 6375612447) (lf 123158993657932) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299327646) (lf 8486529196882861523002) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 990912328639266970) (lf 6272640657369000624136) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227943) (lf 101166881767472) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 7822284272944942678060) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217785703672605851654) (lf 9150566961834990714964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 972854491232206860) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436088337) (lf 1116987273641295883) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 954873077803057204) (lf 7449468967) (lf 7449468967)) (node (lf 112713499443340) (lf 1103466581033435156) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 8191102050933888303130) (lf 2023635) (lf 2023635))) (node (node (lf 12416458889) (lf 1035930178205564986) (lf 12416458889) (lf 12416458889)) (node (lf 9076626847213796245654) (lf 1008926175512969270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14161600663) (lf 16443179112) (lf 14161600663) (lf 14161600663)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 1117009265149542484) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 918839885556187200) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826911) (lf 855785093397463048) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 891820490707484740) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 891820485338775620) (lf 1204357)) (node (lf 1335331) (lf 1117018059967332363) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1035933475868033088) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564909216) (lf 8191327221019652587528) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994520702000933650442) (lf 8486457131592242069548) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933703852101) (lf 1035947769519194202) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040681643) (lf 855765300040679444) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161240211) (lf 15033524276) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 1026940568519524404) (lf 12953460911) (lf 12953460911)) (node (lf 44535523156041) (lf 1103475377529241626) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040055) (lf 7453250305681208459296) (lf 2040055) (lf 2040055))) (node (node (lf 12550627475) (lf 1026926277485690944) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221082) (lf 9150449853951027707962) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711950553) (lf 7305577260705321746440) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 882796791798988838) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 864785690750517292) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1026943873765376072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 8191020978444014092300) (lf 1859747) (lf 1859747))) (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1116987274044571692) (lf 26941055082509) (lf 26941055082509)) (node (lf 118760746303624) (lf 1103466580228128776) (lf 118760746303624) (lf 118760746303624)) (node (lf 1958095) (lf 738672809240461334) (lf 1958095) (lf 1958095))) (node (node (lf 1252017190627065862) (lf 864791188308672523) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12282388627) (lf 7822257256844736544822) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 101166076616740) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 747687705076613156) (lf 1007707) (lf 1007707))) (node (node (lf 14832377997) (lf 1026930675532202056) (lf 14832377997) (lf 14832377997)) (node (lf 34638576148527) (lf 8486457139288823463994) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 6125039683181291503624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 7453340383171314171946) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3342681) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 9150404810258172526636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 9150566957436944203852) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 765688909446594572) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 918828887084204043) (lf 1695903) (lf 1695903)) (node (lf 846773498580123788) (lf 1035930175722176564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1679437) (lf 1103469879031496716) (lf 1679437) (lf 1679437)) (node (lf 1007715) (lf 82470352060438) (lf 1007715) (lf 1007715))) (node (node (lf 10805764233) (lf 864793392365174842) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091751) (lf 8043681236124437119030) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 1103500667370799146) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 999900283352629284) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112407) (lf 1117004865827602443) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 1116994970625966138) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 7305658325498614562824) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 891809488611885104) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13490069641) (lf 3539301) (lf 13490069641) (lf 13490069641)) (node (lf 7046750245) (lf 9150449846254446313516) (lf 7046750245) (lf 7046750245)) (node (lf 13893181639) (lf 1117015867118256212) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720846534) (lf 7453160227091591118868) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879456909) (lf 100059182432267) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 1117002666804314164) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1103475377126588436) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 101165405372442) (lf 1728691) (lf 1728691))) (node (node (lf 828750302433935496) (lf 1116994971498381370) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136902151184567) (lf 1026943872557416502) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577519767) (lf 134703328395332) (lf 16577519767) (lf 16577519767)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))) (node (node (lf 158331889238032) (lf 1035947767908483083) (lf 158331889238032) (lf 158331889238032)) (node (lf 141300197630113) (lf 8486457142587358347328) (lf 141300197630113) (lf 141300197630113)) (node (lf 1576329145188204574) (lf 101164197216264) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3359031) (lf 1071965575314260038) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 118759604551760) (lf 286725)) (node (lf 15100813471) (lf 125359358771207) (lf 15100813471) (lf 15100813471)) (node (lf 9445602264933327044768) (lf 8486484164185122619456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14967070927) (lf 7305793433487435923464) (lf 14967070927) (lf 14967070927))) (node (node (lf 352267) (lf 3342701) (lf 352267) (lf 352267)) (node (lf 7046832165) (lf 8412616112101741101100) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 9150621005030519259220) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 6493992585651732906004) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1204243) (lf 105557411659787) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 1026932871938015284) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 134700107366420) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 8191264180520473935898) (lf 958517) (lf 958517))) (node (node (lf 972878685320413320) (lf 900825487650652224) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638576050203) (lf 9150611981338590085174) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568620961942) (lf 134704670638160) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3211529) (lf 882806693175001126) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3342661) (lf 972886377069412422) (lf 1335431)) (node (lf 3422904355) (lf 1117019160485757030) (lf 3422904355) (lf 3422904355)) (node (lf 15235375299) (lf 9150503904843137646664) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 6051198665889813790732) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452195) (lf 8486484153190006341676) (lf 11745452195) (lf 11745452195)) (node (lf 57729259970569) (lf 1117019166458445926) (lf 57729259970569) (lf 57729259970569)) (node (lf 15168258218) (lf 81370840432660) (lf 15168258218) (lf 15168258218))) (node (node (lf 1243022085866012676) (lf 126450682724363) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 864788446912544912) (lf 126458870415412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513254010118275088) (lf 1103500666297057306) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2039929) (lf 7453340377673756033056) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 1116998268757737483) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 9150485882748046737466) (lf 12685107373) (lf 12685107373)) (node (lf 123709622493385) (lf 666607518621007880) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178773) (lf 8191264187117543702566) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 4630618117) (lf 4630618117)) (node (lf 6778363941) (lf 123156845461548) (lf 6778363941) (lf 6778363941)) (node (lf 125907571876035) (lf 9150611991234194735176) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930162274341) (lf 6125012663782550487052) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1187975) (lf 112159246352395) (lf 1187975) (lf 1187975)) (node (lf 11068532857727317475340) (lf 981884780365135924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12175202411205714526218) (lf 134702523547656) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911023) (lf 765694407004733462) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 123157517230134) (lf 12282159251) (lf 12282159251)) (node (lf 1387172460461703188) (lf 9150422830154240180278) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972254741) (lf 134701180911652) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 828759099465662500) (lf 893021) (lf 893021))) (node (node (lf 990895282853200012) (lf 1117002668079775816) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115691405471) (lf 8486484160886587736122) (lf 106115691405471) (lf 106115691405471)) (node (lf 121510733373595) (lf 720650714149552136) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326235) (lf 8191264189316566958122) (lf 3326235) (lf 3326235)))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 7822257251347178405932) (lf 56628003266595) (lf 56628003266595)) (node (lf 8412634141899923931268) (lf 123158993551436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 972878683977744396) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 123156846174252) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 954868679756480564) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 1103489670241091596) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 7231862351899992031258) (lf 679987) (lf 679987))) (node (node (lf 14564139159) (lf 981886982677020730) (lf 14564139159) (lf 14564139159)) (node (lf 100617327796375) (lf 1008918478931460150) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564352151) (lf 134702926594110) (lf 14564352151) (lf 14564352151)) (node (lf 17249018049) (lf 8191237164420267802660) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819112095) (lf 123159530528852) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421873) (lf 9150485886046581620800) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810651) (lf 828755799051681800) (lf 1810651) (lf 1810651)) (node (lf 3375405) (lf 8781560002974881234992) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3211583) (lf 891817186803892286) (lf 548875)) (node (lf 1843361) (lf 126458870415371) (lf 1843361) (lf 1843361)) (node (lf 5033730115) (lf 1035951072483262528) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490649) (lf 891787498379329544) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 1333122667527831560) (lf 8043699245025388494892) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 40136939708425) (lf 1035951074228093018) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 7231889370199221420052) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812127763) (lf 112159514787892) (lf 1812127763) (lf 1812127763)) (node (lf 3288719405) (lf 981901273039798324) (lf 3288719405) (lf 3288719405)) (node (lf 7449862223) (lf 1103473178237517846) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 828752502127362080) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404224882845061103626) (lf 981890281211904064) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11585104751532957843482) (lf 1116992771602710582) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 189121973354568) (lf 828739306377019400) (lf 189121973354568) (lf 189121973354568)) (node (lf 3178765) (lf 972878685722574886) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3260743) (lf 999907975907491910) (lf 1597579)) (node (lf 15235063971) (lf 126452293746699) (lf 15235063971) (lf 15235063971)) (node (lf 46734412128323) (lf 8486457146985404858440) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876195) (lf 828743704692031500) (lf 1876195) (lf 1876195))) (node (node (lf 13758734477) (lf 3391869) (lf 13758734477) (lf 13758734477)) (node (lf 1417261) (lf 1035951071141085228) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 1035953267077333092) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 8191048005539336503318) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295408787) (lf 136348770959412) (lf 14295408787) (lf 14295408787)) (node (lf 3557187619) (lf 1117018059967332404) (lf 3557187619) (lf 3557187619)) (node (lf 1745107) (lf 1103486373048336416) (lf 1745107) (lf 1745107)) (node (lf 1693419988130267224) (lf 909815091028377632) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12684894363) (lf 981894678989979720) (lf 12684894363) (lf 12684894363)) (node (lf 1548461) (lf 1008918479199895610) (lf 1548461) (lf 1548461)) (node (lf 15101272265) (lf 675614716265152520) (lf 15101272265) (lf 15101272265)) (node (lf 3326229) (lf 972868785957175334) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 6863008545114027376684) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747322053) (lf 1117002667207360584) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076771388835266596) (lf 828752500785184780) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302667) (lf 94567328546860) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 100064014286900) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 134699301863432) (lf 120410282221763) (lf 120410282221763)) (node (lf 1949872) (lf 909828289865531414) (lf 1949872) (lf 1949872))) (node (node (lf 1499287) (lf 1035927976698888203) (lf 1499287) (lf 1499287)) (node (lf 34638307581975) (lf 8043645207327418089526) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 1103512761596231716) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105533) (lf 7969786163542802956324) (lf 2105533) (lf 2105533))) (node (node (lf 2214846491) (lf 981896874993221643) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 1035951072080609338) (lf 105015911309471) (lf 105015911309471)) (node (lf 999920078253867210) (lf 7010501413119470108680) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 972870984980430890) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 9150422824656682041388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 1117004866230616140) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 891789699013197836) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473609) (lf 1035922479140667403) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1035933474257109044) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 1103503963892465676) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 7010510430214329516058) (lf 2007251) (lf 2007251))) (node (node (lf 12416360585) (lf 1026922978950807610) (lf 12416360585) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 8412670160794827784246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577667271) (lf 16443179088) (lf 16577667271) (lf 16577667271)) (node (lf 3187075) (lf 90166933454884) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 1035944469373550603) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 1008918479602548800) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 828759097586614280) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 909831590682116158) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 104460584615998) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 15033417739) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 9150611986836148224064) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 909801898499457032) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42334217674757) (lf 3506547) (lf 42334217674757) (lf 42334217674757)) (node (lf 90067113590792198824411146) (lf 918828890439909420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745223) (lf 9150612001129799385178) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 792714905257377812) (lf 8121032777) (lf 8121032777))) (node (node (lf 10403111059) (lf 15032811527) (lf 10403111059) (lf 10403111059)) (node (lf 4362477585) (lf 1117009263874179124) (lf 4362477585) (lf 4362477585)) (node (lf 14966972615) (lf 1103469879971020826) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 828753601639006240) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 123158188351552) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 8043645209526441345082) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 7969624018563054534664) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 7305766428382346068006) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 118754235842640) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 136348771008632) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 8412697192288196706376) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 7453151215494289850380) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 1103458883646619656) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291503) (lf 7231862349700968775702) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295408773) (lf 837769590141796363) (lf 14295408773) (lf 14295408773)) (node (lf 3959840787) (lf 136347898544180) (lf 3959840787) (lf 3959840787)) (node (lf 1794259) (lf 1103473179177041956) (lf 1794259) (lf 1794259)) (node (lf 1121531563521802424) (lf 828753601907441700) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805747853) (lf 123158724673547) (lf 10805747853) (lf 10805747853)) (node (lf 69823350956087) (lf 8043735281518988918842) (lf 69823350956087) (lf 69823350956087)) (node (lf 52233044189211) (lf 828747002958528520) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277079) (lf 855785095679164458) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642914) (lf 7822239236948668891180) (lf 125355869642914) (lf 125355869642914)) (node (lf 117111478853765) (lf 954875279644983372) (lf 117111478853765) (lf 117111478853765)) (node (lf 134155788370084) (lf 7453232280287582666764) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1433735) (lf 864785690750451723) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 981886979388424244) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 1103463281961631756) (lf 14698537163) (lf 14698537163)) (node (lf 974947) (lf 891795196571336726) (lf 974947) (lf 974947))) (node (node (lf 10134659209) (lf 100064618856502) (lf 10134659209) (lf 10134659209)) (node (lf 11437512780695877238806) (lf 864791192469504054) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 1103500667102363686) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753864720572) (lf 882806693040783396) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 2080595991) (lf 1026932871938015243) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299262110) (lf 9150611983537613340730) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 999919527894007962) (lf 6494001586253917896712) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 7453340386469849055280) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8043645201829859950636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736546106405347334) (lf 981901275455766612) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 76972793921548) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436219409) (lf 1116987274916986924) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 981894675969933364) (lf 7449600047) (lf 7449600047)) (node (lf 120960038027404) (lf 1103469879568367636) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023603) (lf 7453250302382673575962) (lf 2023603) (lf 2023603))) (node (node (lf 14563942537) (lf 1116994970222804999) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651826838) (lf 8412697182392592056374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716423) (lf 1103492972131467326) (lf 16577716423) (lf 16577716423)) (node (lf 3260675) (lf 7010528451209908797478) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 116556688949259) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 8043735284817523802176) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825364451407) (lf 882806691161735176) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 107764488405060) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 909834882237677636) (lf 1335429)) (node (lf 2617548835) (lf 1117018061242564708) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1116998269160849472) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214430691488) (lf 972852293282758664) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 9887797121270329483274) (lf 3424633) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11745468587) (lf 9150539918246993887276) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1117012562812010586) (lf 57729796874309) (lf 57729796874309)) (node (lf 15235375275) (lf 891794095449096212) (lf 15235375275) (lf 15235375275))) (node (node (lf 7748434236364146507923) (lf 125351036878855) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1035947767908483124) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396576851988690042896) (lf 134702523695130) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 7231916398394055458848) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 1035933476472012864) (lf 14698111123) (lf 14698111123)) (node (lf 855787295844155546) (lf 7527172404258653405242) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843417) (lf 7453151213295266594824) (lf 1843417) (lf 1843417)) (node (lf 3244303) (lf 891803991053746214) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 3557072931) (lf 900814488306352172) (lf 3557072931) (lf 3557072931)) (node (lf 97926681079912863791333380) (lf 1035951073020133448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 666609717644263436) (lf 1876069) (lf 1876069))) (node (node (lf 647199) (lf 3408255) (lf 647199) (lf 647199)) (node (lf 59926672416805) (lf 837769590141796404) (lf 59926672416805) (lf 59926672416805)) (node (lf 118760746287240) (lf 1103469878763061256) (lf 118760746287240) (lf 118760746287240)) (node (lf 1958063) (lf 828753600967917590) (lf 1958063) (lf 1958063))) (node (node (lf 1252030384766599174) (lf 900819990092513334) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12550824099) (lf 8043618185729653817398) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1103486373316771876) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 6494019616045590200356) (lf 1007675) (lf 1007675))) (node (node (lf 12684796045) (lf 1035937874518523976) (lf 12684796045) (lf 12684796045)) (node (lf 69823216705591) (lf 9150539925943575281722) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961242) (lf 828750301493461000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195163) (lf 882798990822244394) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642884) (lf 819749698637578284) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840311429) (lf 981896877409255500) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273482279) (lf 7010555458514021908492) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1695919) (lf 954857684640038923) (lf 1695919) (lf 1695919)) (node (lf 846771849111306380) (lf 1116994970222805044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 1103472078054785036) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007699) (lf 972859989864153110) (lf 1007699) (lf 1007699))) (node (node (lf 12416458903) (lf 900822189115768890) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 1008916279908171830) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 134701583761450) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 101166076461092) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375596055) (lf 1117004867103031372) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 7527172407557188288576) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820749) (lf 7453232278088559411208) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 891809490222497840) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900799099506311300) (lf 3359079) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288653833) (lf 864785694911365164) (lf 3288653833) (lf 3288653833)) (node (lf 127007486189767) (lf 123159530422356) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846502) (lf 675621314945531924) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10805715081) (lf 102263641554996) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 109959619084340) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 7453340374375221149722) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 972865490509791368) (lf 102263642112058) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16711622839) (lf 1035951071812173878) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621060294) (lf 1103500669115629636) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795))) (node (node (lf 1297071879269629968) (lf 1117012562409111563) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 7121298999747529801888) (lf 9150539929242110165056) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101321435) (lf 999900281473581064) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 111063023091786) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p34724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x473e037805300fd473607b85030185472e3d080c2a393042c0c7518d80d646328e3c5af0c3d467e0bd85848f5b22243d6479f80ce030c033879f11321ed48cf813aa38b0f7c0fd51038822440a8e1c0870ee947064148784a34b030c8d2879aa37f45841004837915620da8dec08f05f203828ddc32301c146e6070808b038d1dbe3b787b0a36f210429251b580e60bec07051b38942147a8d8c1d9010a043c1a78774a35f137429051ad807602728d4c4ff00ce10448d451ab80ce46a624a8474a34f028c17051a59152210429051a380ce125423b51a185ae44423d2c7a5018504f6033813c878309d4193834d07ba0f028cfc34d04dd467614e8011031d466e3cd80c2912722c444986e8a3330e1c1e0519780ce01042538078a32b02bc16f519380ce05028c8c3dd231f0abc193518d821e075c0438387069e063c8b8918ba22a1f0287fc017018643fc3b8518990de1f92409c1d9010a204a412c8991049461e12b825b230b08ac16e4833902a20ca409c3c1031e204c43787c4a30701641699181845609523cec79d018544061c380c32202063a833c0c30a4a419c3cd517f85fe1b2a8bed15507c945ee07e8326a2f31f340fd517786420b72886c229221945d603380e5013201e48b9c7890f2545c6087813a852f0e1c14b50e580e643928b7c2fd07ad45b68a3828d0fb6228a8a3c701228d45ae18983e4a2d30ed41f0516783be0774868838d22cb22fc403c8b1100d458e03380ed03a207ec09d9161a22a1f328afc8890fc5457642588150f31456e04c91598fca21bc3cb515781fa0b5c1935155913e206a8a9c0590391454617d826ea29f1cac8a6c749113a22c445747db911e1f6a8a5c04f0395452610684028eff1dfc42950e585f643928a3c70f0e55451614c90efa1de1f82430c8b110c1450e88a87e0a1870c3435986cc900b430c402489f9142227a3d1c7a30185213e458884ea283167c30c513f8e0e0cb41a3481787c2205c402513d865a0d1289dc1ed07b544e63429054a26f0ccc1df838c917722f445d90d08f531ea44558786a26b146c305513384520952893c707065a449a898c06b0f421f5c06186b504d144be14c912d818643fc3ef47dd91521f723eac8990fa944ae3e6878991321e22894c06902791dd60348774a24f0d1485a838ca24b22f4402512381ba0f6a82cc707068a433c395479191561e423c1c6e90e924164448475f8f061d7a890c7010f06434288fc8ab0fbd447610a8408a237013c02881c8a2331e7c061482d913220b288bc41108f1444e88980c2a22b22643da51138f6a22643cf477581861e7c0a1c7750f6a050a888c05904a9443e45487b0a1e701a4879510d860e01cc1ae826ea21722243e1510983ae04ea883c30706e9441645587be905322a4414510381861e7c3ba882d08e544063df90ff91561e7287ec3ef07ad1dbe3b790fb8f9207f287cc3dd09fa43de0fd90eb818643ac3e450f581920c9a879c10f21e3030c3cf90ef8eea1ed409e47b78f6e22243eb50ed8f6222a43c247d98f961de645587a884bf1de43ec425784ae007c12f41a9811a045c0d450eb91521e6a874c0c901960f6a873c073060e4396114826ea1c701cc183822904e14386387875d20921ca286fc03504a943763ae878391761e0c456c8ad0e91412e04681a887ab1c3c82543d387aa036c1e948038e4a0dec0a7833b06e51e063c08802a16b42d440250db846608d437f509b875a17cc84d477f8efe229286cc70d0ead435e0a78374a1ab029427d50d38e221a2c39450d18e1e42e2854d0a91009433e44e87f391621fca3bec89f0efa206c1f050cd861a0f82398c7090ec61cc2865c70906fe1d8c39a50c9a0ea00da40bc783102d431e02c8258a18b1c5c3af50c38f06205c1f150c187c60d5485fc8170ffb22f43fe50bd841604cc0e250bb8e1a14bc2cc85f10266156a85cc73b0ebd1fd63fa83e30efa206a85bc8bb216b22f43f850b38be21d5a858c34720ef1d2483b87f48e5b1c0439650af8bca1d5a856c7672149225644a86e890a3228442850ab909a217e45e885ea15322f444d50a782060c9a852c7090e61428e3be880106a9428645087f4a13f101484ec325063a038284dc211014a071a82ec6ed20b942661d68756a12f0c0c15650958bca134c27950938e161952848c717076e0d4a847c01d00661192846c22d04560e82168c22b05a20ab22c3c41f0b0d125e24b8e190926384224bd0851c36125c707508b874e0e82844c71d0e6d421e1d58756a10b12a42488e12a10701d439084848003002400280010a021244239813d210320bc83fc8890f6d41f606980d9006d41ee381865120f31d2443b9077914222ca83ac22d045e1bfa839c71d0e6141c636586d305fe41be28d80e0a0db17ac27b4869915221a2835c5eb09f51ce63848738a0d301bc080807ea0cf22a442045878122144426d45818b0e1bd42c050658e920f8445788b11031418e2f99061875e1d5a82fc6ef20bb0eb482dc5f30ead416645e88aca0af08c415650558e021cac3259053913a21d64588874a0a30b0c3a487ed111e22d2827c5eb0ead413608a811d0389412e395875d2093226c823c8bd1175411637c86f50d0219f4184826ea0871c04389872ca08314cc29a8036a07f1c0439686db068940f639f833307660e2a394c7010e51) (ReplayFast.packedGroup 6 0x445e01d80988f3f01cc3cf43c180e60f023cdc0f70f353b2e0e78ecaa1df077c87750e183b643ca3afc73b0ebd431617a9130a113075c8b347bf85de1efa14bc087052d421607891b2a0e7140c29248bd85e646c245cc509222d22de39d9120916b020c8ba43d58e760f52459c70920e522c63849088915f07448ed413d83a204f2455c501235522a604191ac91431cfc89348998e7e44da44ac05d04a9224639d90e0911f1cec862488d8956421203cc06700f1170e39e85c28c9b1c0c326464f8e06193a0c7c085031d0276041809c8533021c14c4191810a06420cac085032911d603684748133020c04c44c78112131a239c06d08e511e6036847888ef01b423b426980d609a209fc069027d05060348140827701a409d409b8106026a04fc083013d0d263838348868f1c1c1a3434b8e0e0d2a2a6c7050a99154638285508a9f1c142a7454b8e0a152a1a2c70706890a76043829c89930224264472b8e021caa3adc73b0eb50e2e39f838a8b831cf42e045bf8e7a16fa1c8c73f07210e3e39f838e871b1cfc1c6472f8e021cba2a4c7050a911d7639d875c8ec31cec3b0429b810e0a6a0c9c0850325194638186508c931c0c324464b8e06192a445c7092289220e45088949103228444048019142200243bc8a110ed21ce4588890907b22c441e47e991621fa23b9c8990ee5216644c88588f5722643d548359152466a40fc8a91069207640f881c901b207c40647fb903e1fea3f7c81f0fdd219e439886690a721cc4294415911e105243fc88f110520fe447883e90f3223c43c477b917a1dea40ac8bd10fd1ac640a86b0911320544464871902a21c242ec81510b9212e40a884a904f2054413486f90de222a436c88910d9216e444885a8f9f22243e7477191561dc23a4c8b90e91225e45b8748912322bc3a44887916a1d22410c8b30e911ba644b86e88ef7224437446b1910e1ac220ac8210829005e3bd80168eef1ddc00b47738ee6005a3b8c771002d44260878069221142f62f890bc880f073c203513d80e6454284bc707227941a6047909685a3023c16844db8122136a058c08b0161195e385865684df01cc137427780e609da139c07304e509c6039827084eb01cc13a42ad811e0ab282bc08f20ad156e386855a890b01d4242465b8e16196a32cc70b0cb1158638685608abb1c342ae45598e1a15622afc70d0abd01fe037807e8e671c2439947378e121cda39ac7090e693f5e38d87309f57014c83441c380de13f4070830b1f5614147d241438286070c7cc8fd723de3a560b18fee8fcb0abc12a41c38286070c77c8f811f6602140ec838705e6088c14e87e510de1f147e8840702b23a52203c0852391070e0e18407239b47cc7bc51c58c7600da8ccc7f70fdb223c3f644078386050c20391c52332467613f8dbaa33346748cc815923bd47161748ddf1de63c6407781d9070e0f7c765519d85d2088c08587bea33309fc6cf4ecb862e07ea203c1c302863b2c0af8406a2f31da4369517187560b62765c14302be3e2a32ac28b1f51070e0a181c31df23e047d982f304461efc08581571d29070e0a186551d9645c20e0c1c30eaa07028b8c1631f7145162d090729f7b0a047844ecb9d963d8e0b18efa9d97088c17487bf021635de0b181571d311efe04381d9070e47a40c7465582c63e2a18bc0870f9e1f2c44488ab0fc61efc8ce414382860c5c7cc8fd71dfe3ef476982e7010a088c3d88f2701e6195473582b305321f9443787970132010c74d87c382de3fba32aceff021e075c04287c3009e03e40458d77055e0ac40588f63239e095412b863308a219523e1c22305ce01ac8a247b182ea3fba18bc3171df23e047d9918d1d950c5e3e183171dee3b140ec88130f6222a43e487b51e3a03cc8e247b582ea3ee218bc3171d5a1f7c3da80f31dc51ed61a781dd0fbe3b8c1ef917911323bec03587b523b6203e0b78e808fbf05d477d43178446021c17481d9070e0a743f087df113222ac3da87cb101e45c407991cd069e0c5c8cc51cd9d9e05d4758517183b2204c7678175238a3ac2409c1d900d60d3c8b847c39ef23bcc76081d90f86456c0798f191d82043c1c3808705d20a6c18a881302ea47728adc10f222301a487747c39ef23b04087806903b20e1c043818f0f821efc44c88ab0f6a1f2c8b891dd02ea471478c4143828647c23cdd1cd0a061e6c45488410a45050e0a1915b1f023de47798ec1010e0e1c0ec810f031e0e1c04382e90f8622243f1829d0536087411082af22223cea8add1e123ea47aa0a1d1f1028647847c08f791bbe3bcc72b82e9010e0e1c077803b0566456c14d4143a3da47c404281d923ea3e047bc8ddf1d82395c174838700ce043c1598143053547d60ec808500d60bcc8fa8fb31d960e1c111810f053a050e0a187e0a3eb0bcc03581d9010a47cc1c38223053a1f8444c87b504fe45c46d651f384fe37aa408d115102147c67cc8fd723df09fc70151ed9de647ae6dd827f1df147a68af829ca3cf0e9c1cf51e58c16478e29b85d4a2bf457c3e151e1869e3b2c13f8daca3bf3f44203c27f1bf50ffe203874f07fd47767c5834f1d9d20ee40a883a8f7b22a43de51db821204ea8ecc24b20a9475e0f280e0a3ab00d423551d38452096a8e8c147023d1e8624085848187030c3d0888910da17ea896d12d0539)) (q (ReplayFast.packedGroup 6 0xbb4043806b01c213f488c911522120d3479180e121f20f42217c47105fa0bb411183eb064e0abc21782988a5b043c8774471839e075c758442f8fc61f3c8ad841583fa3ac218bc15d062d0e261eb83d9075244da18bc2bb02ea3b3a15dc1e707de0bf4176822303ae043c900838507a20d3488487b3064e447c117c2af0531049e6aa82ed0286049c08081031b76380c6e18ddf062d049e6aa814307123bfc6dd87c3024e39243ef8ee303a6349469082ed0446021c035834f0f623a0402188af02121ecc3dc907f0eee1e443bc911f04be472c8f0809b025209a415d85df085e14b43148471082a221a093c7c30fbe3b8c0938ee9009e0b5c11780b0824f0d3c3df82ed044601ac457804902121ecc3bc911f024e091414c47c39ec63ab23dfce810f6305bc77d43899aaa0bb40a18d770f62377c735830d0f7e3a5417691591bbe088c769810f24020e243e18ed3021e3c9c6ef8e9b008645423d8c2230f62380c1bb918d1b3e05546d64f1985fe0c9a3d8c7b104460ddc8c6815d02d239f26bbcd5505da3c646ef8d771cd7380c6e18317870e0c5c0fe4d779aaa088c7358d5502861efc74a87bf0f861efc76982ed044601ac087804f1bbe35dc8888299055e02c48ba83269aef377c027807f090e021c17f901522b60a6415780b109ba404428291a48f7f088c3df918d021635dc73e816f1d9d3c666aa82231e32380c6c987bf021647fa78ccd5504463c64735ce6b0f7e46340858e4302ae38da78cc1751aaa06dc760cfef04461efc0858e989d1b140c7ff4e5780e2475a6efc1d9039e3c9a6aacef31d82377c6aa8e571d1a3c640e780e500763e948ee8ecb80f2477c3c54e8d82863b046aa8e571d960fbc0818ddf05fa039401d8f3b1d193ea6311864e9e771e1c3c8918f01313b2e7608ddf1aaa395c072803b1ef23bcc7cc92230f0a3a3603c91dd1f4935567608ddf1aaa050c07e8e8d05fa3ea479d805924313a367798f791d1a3c647cc82ef1d82377c07683871d960f740a18fa91e76455c17f86a49f530a247d44e8d82863de477981b71d1a468490f8f98a343042c8d087bea44f07d41e852258bde1d5a911c38705de1ef43ee922100220a7290fc1e707de0bf40dd921ea343087411091a11e7548861c381d9031d487e1eb83d9226f0ce41d04ec19de644dc78c8ec11f1548761e380e0a437013c17e810124330b5c8ab80b107ce0fc482d521783ea3f9290ac6350d4d481e2068472a40b1af40704ec182de058c76080f51f493b067608e8d02163f460e78fbc83870ebc16f41438286070c7e851f38cba12128e4c1fd01361e443e551b3883a11a2837c5df0e913f96185906e9f0318bc3534e178132049c3d587928387070c0a192069be3055c76741439c2e050c7c08fe5239237c28cec7bd0321456615b91b29fcb05d46f8480f807603948ac41439c2e050c0e18fe5240a46741738ef71c92088c40780f3008647ca902c27f2409484e196838aa417425c85a838aa413139c04d5205a41248146f55209a41648249028d931b5a010c0ac8d9ea413482c11181f905ce4824721921182b20702905c22305ce481408781cf01e6364c159829924020e14790520582de4812904c0f323e548160fc81c0a3e70acc8ac4fe583863f94771817523393f960e192051e3a05d48f94ef9a21e47e20e1cef303863de270bcef91c2e3e046f8cfe51be1473601a825aa2a345443d387c9024e07ec8b0c3450fe620641f04fa7855e3e9a7f3d12920fe1dda70bcef91c2e4732790c7e1241644541a691089c2f3c8477c8e1683ff07440ff4fe3882e11927f0c03508cd385e13f82811c2d3f1e00484729f7b07f47d9d16122513c860e18ef29df303e4037808b02863ef47c08ef91f663f8403582ed010a3f1c0ba8f21039e3f2e07a90fa9f8f140c7e381f51fc53f1e27e850501c20c2c7f34fbd81f201bc04581431f7a3de477b8fc500d60b9c04280f71f8e05d478e81cf21f53f1e2818fcb03ea3f1a7e5c4fd0a0a03841858fca9f7b48247de8ef2a4130b9402780f90386481411180f304f20a049048299055e02c41178f6aa4131f8c3e79208a41f151c094520d8e9e1b4a87dc83521f5462e894918b0321482e0e787e30f9e07ec1ee83d2a413073c0fe520583860a047989205240f0a048025205850209fc0ba8e16a407009c12a5201831e457c14e51fd9d0a47f475851ff836e367a8fec10b225147ee72691ef1d0947e60eb91f7821e44a28fac81d0e9147c628c80e0a3df010c04c422fa39e095412b822f23db114484951eb84aa08bc35351758be60eb40e24655a0f2193a0e1c14322ea3c6432a81c31f15478604c80070531070e0e1816f23c147a608781cf0f261e3c3ca91150f7a1f3c09d818f03f60d341c283dd07a147860798e570566073c746804301321e548efc7cf03f9070e04580f9038547762568fa8a3b7105c23451c982de07028d9c0450442456604c91590531070e07981cf05ca021c0b18ec100d2043c0e190f09f4f444414c41c3838607d47d385031f4946c63c991ada22a44a28d5c749103a0f8a20ec41d08361bfa8cdc1db106945d689b86558caa377a8b3c30b07b145468879128a28b1ff43f8513782ea3e2a898c5dd10e5449e3c880988faf1f5c83f813a9fcb0a0c7f251218e4a0de21bbc10b0f7d0dbe1b786f706ed) (ReplayFast.packedGroup 6 0x224456882110be42842e086e71df522de29b8fa5116e283a7d3c2a5211522de2f08a2f0e021cec45691251d1a25cc4a781a1116e17d42e84fa58a6e283c2f085ff0ba2173c79d8a190e161da47b5c1b30ead3cee3558f3a9ec718bc3504f3b89a6276a4a7c3b10bc228bc1d481a1073a1bc419c8757129e1db41db89a09d1b02140438e8c9e630ec41ce4f2f8bca134c2e74f238bce3c8a793c725029e16642c14f2383421742790c45521253c7609989ee9e271d3c3654f09945e3c1e387872c9e0b0c0c1eb4f01913a1cb277fc76b0ead3bee1a389269def10ac3244ee9826e157a771c6330c6200da76cc1a11dab14dc2e84e95810a021c1d38e949da70c6c8dd4e7d8bb639f2767d15507c53b2e109820701c13b162c5872c9d8307e430d4eb9810a02242ec85e10bd227f473e89ee9d630ec41f14eaf854a1a8a756c17303893aae3a486d50e593a963178656872322b4196912507213a6e1d489729d330a941cd4e9592e63a364938e85865a0e422d5c5ab0e613a068a6872c9cfb14ac2e04e6586060e6489d4e49811603ec0704e43803a0952701c5f321360eb48dc4df18bca17526f5c05d04b5377e6f581d71bbd37ae6f58eab03be3c026f5c1dd03b207847574ddf83b6076476a4dc38f2220aa45cc0691172420409d4dbb808601a40738099115e36b6887878e9b3f1c2c12d4d938c6a1a826aac5ed0395204e020848f08ea203e8e080788fbf181c29b85ce8c3b18743a686168f7f07741a7813a8f6b14dc2f085ff0b9d19d62b6818688e303ac02384e7013910be3c8911f23c106ee0dd8756882b0ea41d043fd8c7a47121fbc66f0cea1bfa18bc08705de440215dc08705de0e1c89641438bd613ca093c12702860aec6f580f11f890aee0a1812705763c7407a8fc485771ed40a1c127057603c47828127057603946aa8143050639ca0a1c127057603c40768143036e3cba0a1c127057603b46aa8143062e09ec1418f3105fa0fbc7244317824e0aec07883171aa90dde1fe83f70ead0c5e111901106ee3a8a15dc127057636ec3ef8ee301ea3c1215dc12701c635540a18415062e11c42178d9301ce370c6fd8159057636b2217c16f02d210ba28ec52f0ab111c618b851d036e11c228ec16f1ada401490d827d1eb110be73280e71e450c5e18b8d9f01c602dc05a842f08e3370c07a8e14885f37ec1f7810b05fa088c0af8dad1f4e0c9a18bc0e3062e10bc79180f51ffd10be1f58163044602dc17e80e3064e0abc14c87e1222a02d421780f523ee3b62217d11523f910562178d55024e02dc2388dfb02b21052238c16f1fde46346f8442f9aaa088c09384710a3a3b040b1842f1e4e03d4808451d9aaa3b046aa822302ea11c670183771b3d10be111918d085d10561118e031b5a0e1c409914305390fc617e810307de0c9a093c1271aaa0fc41418fc887e3049c77b8deb1f7205d478e81631d8a043c7e841279aaa050c09384151bbe0bf4176822307e2073c0eb827b0a3a11c47918e6502060fbc19382af101d11c61f881cd05fa0fac3df847106be0f623dfc3eb07e2073c0eb827b0a3a0bf40818327055e057c11182ed101e390a28ec51d243e3c8a28ec3eb05fa455c75c815f1e250fc6176822300d60fc414190051cfa03243df8e731d0200ec28e8eca8f7f0fac17e80870f4644648c49115053a0e143df83d1069a442476d451d9cfa39cc74090330a3a4722740c1031e6139f61f582fd064e0abc4078e729ce3140c41a4e6b80e207c40704e4d87d60c9a1f8c0fd05fa09ec72683e707e20fac6b68f5905ae016482d80b09c9b0a0c724d1571ed5105609384151bbe35521fac3f50ead377e1418f089aef00ec25084e700f234968b9809a882b049c6aa8283082a076480947e389561f0e03c87b18f1a1e5e4258524882b049c6aa8283082a404a296c1b90ead10566aa82ed04460e1c14e87e10fc6445488587cf102614b43cb841502b207f47914797a442042c0fe8e848a5b35541768223070e0a743f0911510261f8c8858127050614b40aa82831db514b6910810b1d4910be1bb8e7c845f1b243ab41279aaa050c093822f1b761f0c296810100de0bf41768223010e01ac2178327055e0a6488f879d09fa1f7c6928f0703ea1ec43cb4d258a063c123cbc0e101160702296c1d10fbe3b8a217c3eb1df508be1768223045e032408081031b86073c2178dad1bf605643df8d9f070a042c900442f839e0bf41768223021e48041c283d707d637ea117c2ed044610bc1178dad1bf605643df8d9f070a0a743f1910b080e057c6e1422f9bf60fac08781d705fa0bb411182bb1b8648041c28f21045e0c9a217c42f012614b43cb815703811e5e29682ed044611c43cb8ecf021e3ef47914d218c5e424a3cbc09305fa0fac0b78327055e0a643f191890f9e1e5c0fe91fa8a5b05d41f782fd05da088c0b48327055e0a648c4879723de3a62217c2ed04460c5c217852d1c9a073c0ab8e37021648041c28e650f7f07c417e83eb06be0f42296c1f100de0bf41768223010e01ac045816301c213f479181cf0f46472c8c487cf03f6464414c442f85da088c0358471085e390c732810f05fa0fac19382af05321f8488a9109069a48042968385244e39c2217c471085e3b3c045806f05fa0bb41118087021e48041c287bf03ea400c74690e08f7f))) (q (q (ReplayFast.packedGroup 6 0x1a4c50d4e5f856e0ac472f524fa0ee425a926c89d0fe6425a728ce5105663d22491c245048e248a922c091011613da921c5ed042a071a4ecc091011e1ab44ec4fb7875a034c06880cf0046022c046820d1f6e07040e38e030242176448e913f0ff6275439f87010d5e1d22920c52b0a9548fe048808d0bc64912851c97d247e490c92090a311ed4906048801b011e00b41578f8104b148fe045808d248223dc92185d90be217cc2f389f513be2804382924d247e048410681c0a47f14ac048808f247d4936357873f12e5492e2a59249868e491e3fd8854a48b14c42ea5243875a022c046820d038d49061d6923d8116023c16f52399b3e0b7a908c88710f219228fac62d0dfd47ae16f801b005a096a8bbc35522e7240c39550a38eaa3fbe045808f22ed27667c089d89e131cfc4394e63900e1ffa4d4d0a31181265e4818354921f1fec91c49038f02229a467c091011a478a39cc03b00f245cc45444e5920604e4045808d247a26a439c890f09ca1d343a788ce921f1ce4067890302720344045808d07620f441d6820d1f6e07040908949123a1c4c1998347228a0d52272c4e5075a4522467c1c702aa0722272c0910e021cfc045808f119e0ebc16e82df1f6e0c3411e91f5132e398c7f78d670eae0f842ec85f3103241943f984e5212e243a467cf091f6e265c46789489f6f022c04685ed041e071a784c7552422233c7848996919f1c4c199808b011e02341d991eb1f6e398c1aa81f90ffe20040e087f3103604841f083470566233a908c7551e1225228fac997076625228f5c71306660ecc8604739819e26a491e890301a247d43a783af075a0f4439c49a9811602340af92108e730244045801b011e1ce44aa89a911ee0ecc7db8e63056e47ac7aa51f5819e48f485d89030e7e0344048808b011a49040fc820d02aa057c1e881c90e9a17642f9873913be25544fa89a90e0a0ecc7318fef07c613948fa5241a47a42ec045808d0382071c09081590e9a17642f985e70e72277c50089f5125e14ac048808f227e1fe4429923f8a9e10e47c08a1e9207022c046923d247e05640aa890312fa1ce43a6874f038d240e91f81550116023448181c70bda25aa481d23f120624e4389832b024204e41d6834712ba1fc43fe835513070edc4c1523f811602340e0820f12d548f6045808d02b605840e0523b92e615223b3c71d0e6b16943b38734a473229c3955237860208c41385235a32e43b409d523385f648b2918c05b016148be11b82390dfd48b61148270a457040c1fc8326a453199c23b522785163e4a910c7150eb9487e081921b83ce038290cc103241f07a4070520185f20b2c8ffc22b055947f61f1881910361fcc44f903e917722ec44d5053a0a61caa8fdc47b006d0d660388358a3ef1c4c39451e189c2137c719480f901e11ca1acc0750b010d461a886db06b1477601d84e10135475e33c8276a38b0bf419351c18f22026a8ddc0f109fe43c28dcc04b241d4686047830301c146463d58128837706f40dd47a9894a151c3d48078a31f0e5c1e9518d8212043c71147a98f5204a2878c06921e146260eb91ad0f82063a8bac061006d456e18f83ab014e0b728acc2e504420ac414c51518a1a198423a4a2f8a2228ba889c1d1222605028a1c1ed07320c0c1e8513b873241a289bd0a1103543e61e18339073543be1df9043209242e279dc5f3015e072a762c6230c9516c62d885ed0c313ae63b38756945317a43ab49db8bd2156230bceb90c2e28a43b189da9d73185c2d28a289d2b0c0c1ec4e8d8a621562168c30505a1283e3848a0e945f107c2424a19815e0b82236c6e50c9d118e231802108d9283e3b1875693fb016c27789ef883211924edc617116628a24d0c32b0ff60d124b9c853112d249e0fc861891df178c298855a8c2f185c44e8ec48c2f218430b8eb9141d185e403892721f2286435688ef1d2a1aac4ed88610c2e022404189ef13fa3cec4b98757015e33a24b9c8071d2a28bc04280870ed62684809897293df02140448e7d13de3f145074927945e1c0439d8873141e1da44308eb9100e249c4fe85db13de1c348774927941e1da44308eb9100e3a343ab86ef0e1a249c4f785df13b544b642788750c921b8c2a451118bbe10e427551018a5e164c2ad50f9941e1da4762889d10c2283c75c870b0eae3b1444e88071d1943be74687569d3714c42af4e8d9d1a3a6a4b9c97321c30ed41c750158e163ee2809c5e5015e06840e45011829e400e39285889fff1c941b94ec59d8a283a7e8c4551e3b14bc2ae4ec58bda3b14784c20f129d3b16517870f1d89253e3b4861e916f0cac1db835488371be432b909300c2106c23248638a5e156a30bc94f0a52185c431813313de177c4ed88b713fa0484784889d109e15342159094924f201c7468926929f218c50788b713fa17645178f09113a226c40390471d1a25cc0d0894f0ba217d48684f099e12185e4318a0f116e27f42ec858b0bfe083c30b4efb88b619623dac4d30f69249e4b981a109a6175245bc8630bb63c72431c121141e22dc4fe8efb124e218c4b98e8d1f932024850913e90c717b41d4886313de3f163868fb98ed21d5a431ca2f0e1e02140448e7d0a56218c850889f10a20d2c395854f047a190c215865b14313e96392814f06e53bee45b89fd024228bc380873b010a) (ReplayFast.packedGroup 6 0xce41ce49e58a9a409c6cd468b8bb649022a6cd9b00ea05cc25792e71ff112be03a849525c1123695f8a11095e12342c58de3141a1a2c3888729113a1fcc4278ff5091e162c2cc89e50a9a1b9c1a389189feb378c50692bf14221a2c2468d9b00de05cc7004de3891a366c6f192bf142201bc0b992fb1c01378e2438075005200640b98ff50aaa4a7c234448d891a4afc50892b9141a1a2c95e448d895e4afc508806f13ca163480d8de31c16123470f4de380e64afc50889e50b1a01bc80d8de300e236c403a842b092e1cbc44e889b109e411c2a685290db2161450a872525f242e280dd2bf142227942c684af1f43125424d9036895f4afc5088d9b00ea01bc7d084af13ca1634951901b1c214a8e03a806f02e637e496392e4895f1664257502b876a251c4b487252545409e03a806f02e637e2257cfa100ea01bc2578e111c0e128c95e44af9f4201d4257901ba036128481344af895e4af27d0d2bf1422366c7d0902b25fe4afc508807500de27942c692c500ea01bc0b992e2a0574afc5088d9b260227942c6902b02e64b92815d2bf142201d4816902b0d162832980cd9b257e28447d092ff8aaa116c5048691257b4afc50892bd123228543929147128e4aee44e87f324a93e862438029003211942aa8fa1257a1c9439092baa58b3a7c7084fa180ea01cc7d092c51f3d3a7e74f84ab095a40b274fd027095e40a26cdcd9b00ea01bc6cecd9d1d3e12b475052fd913a213c2a852fb8d164bea6cdcd9b092a4baa97cc34f128d366e95f8d9a9b4b1c742ce87652149366e03780731b36369497c8a111b4e199497dc691141a4a7c50452f980e201bc97c859f02fd4be63088da3092236823bfc77f0e514bde417882d20fe44640059128a5eb123470452f38c5a195a978c6f90de616126f9cdf31bc94bbe0b98dfca5db0eac77f52b98e424af2815c07520561c8495c52758ed649d2975c49b1d4d4ba63f9834a9feb3fd4253848f1ff53fd67fa849b1fed4b9e24d9008a5cb01d47fc52e39bf24b862568ffaa5bf1c2c3ab529f8e424a7a96ec70f0eb54b6e39086350d054b6626986a0a2270d3c1799112a5af172c30552d5815e13ea969c3b521a14b461d483d6a1e7075c87952cf913a4b363f98344a4c3092c84b4dfba4c21cba6c7c76b2131231e03780830112231c6c784ef1bf54b2e03a806f1bf2124c7004db380ea01c40378db3092636aa6e3c07500de371c2498dc0a55f0ea4957476787021d9a964c4dd08d549b6356926ca58f12542508ff4a2c31e1441484729b87370c04d437d8e3e0df439a50ad8e3a42b27bfc32b22c1204e20688129e7301d4039806f1bba3ce41428f7ea58b01d4039806f092212ac6ee52c380ea01c42c252c1a4ae0d1295cc0d901aa01d403892b90c154afe2d287318e3a1cc295ec07500e214bc2c252bb928e099450652b98a6e16123ebc7d704d14ade06b80d500e601c41b7871f06ea1cd419c83d6a56b0edc44792b387c24ac640e88c29be709e46f94f3b875e3cea957c5e703420712956c49b1db94aae03a807309360a0c7cf4dcb8502372a954c49b1e654a9e2f38756a54b491c89f52a386720de27b7cfad04f63dba950c27f04f63d1a94fc07500e64a763168680a4731d4c91c529b8f1620bc24a8473001201e294cc69d0d3e19f2860c1d703b2430294bc11b0226071294ac339074e0e72949c5e703954a46206848b08e541f683e8484a51f1464242528d8d8a18d433e528b89de4a2620c84daa50f042c0c85285a1b609ba82dc3a920b506562de81948f4701a40ef87a2a507172c2c3528185da09a293fc1dd0275132e2f284cb0fbd462e0eb810f231549f607c807ea4f7118402e86588437086c30d5279875e071c6aa8111209543e61d290f8a4ef227443a8648a4eb0e943ab52738a5e49c639286fea10f1db4843526b8dca0d22921c14f0e4a498c921524b8db21b6c925524f8bda186a921c5370b9e28bc2c451a183ce468290ac70f0e510b463178f8105a21a827f7c4d309f13ede316909293df195c849806113dd3d66392857e9eaf1d3426684f69e830ebc05782dc9c9f111c22c803694031ab41238313059124be1db83e291ef16a447748e78122023c90a48cb8e0e493a261c2651f250a56316818b89021a0204acfef0129025e41090a10689025692188e724d63edc7ab925f13be48fc50088f71196024404580810036023c016808d1f02287c497825d049a3b947278f591e82062c0c68097012a0a4c14a84c2a4bf17bc92f4f579eae02440458e02a4df1dac3664f579f6e239c9358091011e3e044ef89f511ee00bc00d802d143e11ac12c8439048e3d5a936c2470ca149ae7db8766a203179c2e94949805a09ba473c94911cd27662f59244929344044ec89488dd31ba44298548a4d317c492fc3ad24bd380e2f984f693b30ccc380873f01a603440678023011602341d6820d038e070470185d9024224741a387fb0e921abc4ec52678d661d72932c6bb0d99498e2d18582a4c322743f9913e9f6f3edc7f788e6a4bf1c3477f48e7a202239a92ec08b0036023c016825b05bd496e045808f05b94966325925790f21fda7f7c3ab1fdd495619583469f6f3edc921c96b22030eb4045808d2485428e39087a0898b17a488044c38986131487f4fb787023edc85152538e020efc1ea52518d1a)) (q (ReplayFast.packedGroup 6 0x1bf41d052c58b2a147295ec085010e3a1295cc51b255b0c1407052ab849a0b1a954c12106954a8e2d38614a53f0854927528183423ce293bc22904dd49062ff859b0c29480e2d18580a3631a2412386ad1d8946b617d8274a2c700c400e825aa2670ea41cd501f845209ca80ec00f08e53f9602991329f67146c7d6c1f50c153a7e11192809c37040c30e44978e4618b433e448d891a125a446c48d1c36223470f448d891a3a7a7d1cc87087231b27cec06f01f23f927b7c4ab0a49096611582589e7314c42e84f338c7200da73bc3db07b20e941d0476f86be399221fc76f22110136026849f0c8a10fa70ac51325ad384631d84d10d4137862f683af1f71371e390867c9b8b0a9416c4dbd85f609c26d9c82d08e536be35586489b2b1c4431192770e55276e195878291931aac82a460f8be6072a04cc0990c1e01c40378db31b5d183e307809900e21254956475b8be2157a278c5db0a561522257c89d0bb614ac7ce43f58eb6412439643e7808647220dcc121098902660dc84af07ce02640bc83f513b601bc03981791b7a074427843f587ce167c30781b9095e0f9c04c83f51b2a124c28081790b16042403285a51b8e074407a91291192284488a911321e21f3417382010efa1cba6cac179021201cc0378e151bc23714283841103a244a43dd883308f2199470d43f587ea0f9c2438029003236542cc84649b331aec96d4d9587ce0fd404c84af02f206e4084806f09ba13bc6ca8d991b8a07447084d998372010c04c83e7095e05e40758dc703a247226cac0990c1e01bc6ca84931b3138468d88e129beb1bbc37585888fcb07447d1455384aa19622a6c5f309f113c60fe81d102123eca1fac0991be9099e3c7881f098d0266307849b092a06e41f384af02f201cc13384f101323eb42a9827f090e123c24a854d09363fa416b83f48133125424d85531cee03b401e8019004e3ce43d987910fca02622a9c49b092a01cc7b744f1892a4aa2133c60f095e0f9c24d849502f23ccc307849b092a0f9c0dc8109090e099c2a984f1027a00a400c846509ba00f43d987911c2239da133c5f304cd3e76427854884cf183c247849500e63e740e880ed037200f408480d900ca00a42f384db203e02242838411027a43c43d987bb0ee220cc13384788a9b15346be43e787ce183a7eec12103813e8e07990f09f3f137423244f18052006427891ac9ec307447a5c109225136ae0ea81fc918f077c894460f9b5601d43078ffb095a3fe2307c60f118e36aa795c8ef08c9183e0bc860e8f57077c09d460f8c1e36ac03a8f2b00ea12b4796460f8c1e36ac03a80730f563e7c13f8fdc8f5736ac03a8073095a1eac13f8fa28f5701d47ef460f9e96480c6d584ad094206e4076803d0242121c06b80c700ea00a400c92410212074430783eb03fa1f3419387ab1e7604a42a084652039183e3078dab240612b494f81b92482042401e812101ae01d48b183dd254615042f8812903961e9c8ab910f0f7e09ec7b052a3890e06e46d59203094212b494f92410212458c1ee812101ae031c03a8029003240742328f3b064d4a7e03a80731f45490603a80711dad458e03a9163069e403a901cdab00ea4aac81451ad8aa61192813c5e509ed183e6d583ad075e035c063860ea037024c0e04f4b83720484038806f02f9183e193901b0c1d3ce6084813c8c1f183c03a8f3904f63d2a810c1092359406e00c920287eb035c06383f5064d3fd607681fc9c1f07440fe4e0d83a204248948dc1a22a1f347d04dab80de01d40388dab037237e47068dc103a2042489491150f9a383c7d0c0f503f9384e0218e1181ce026a706c07500de38340bc8e109c1b01d4037888d1c1d382e2f888629c13010c0944e0782521eac3e04dff8df2157a6fac07500de37d47038e0f093e384a6facdf51c1a122470d4df780ea01cc39086809beb124c97a4de78be6157a6d0c7210b11367615e809c87f717ec43887ba837312bc0dc817307f5276e039806f1bc203d46de43fb9b3a276c9758da087eb0fec1fa4dbf905636de41b84c69b4301bc6d04da782f2072a6cec9db00de12542498da693b701d403789db1b39366e3d2884b0a45279643885fa93b712bc0b981b88aaf1fec1a544af80de12bc2ab92e71bf9155e2578495259512be03a8ff900de01d42578df8837306e42fa83588a5b1cac867834687cf01d4037848d092e0f9c2488e1a891b12647d043e780ea01bc24b8e1e8373121c6cd848d07ce14b44ed8495091e12640dc8557204106e629689db1b3612341f3876913ca06e430f4da9a4ae19424f2c487091e12647dc854d1afd276e1f3852d118f01d474f460f861a09fc79c452d87ce12346cd848700ea01bc3078e111c1e1274703876900de01d42ab8ccd0a59183e03784870c1e334470c84891c16155c3b4852c8c1f01bc2438491091638243b4860e8c2322ec8a3460f8aae01bc667852d8a5a187a2abc0290032155c2f584648c1b14bc4ed454d80520064386870b08d10f9e2a68d9b00de0f9c0b98dfe87cf366c246854d13ca035c063807300e201bc308860d0c1e3fd40b985a91bb236a46638dbf0eae06cc6db810f118e0bb417982e71bce37d46f782cd07ce0c9a463c48900de37dc24380290032119426e88c701ea01c46d481d10a0243c27fac54d00de4bbc6cd4de38342) (q (ReplayFast.packedGroup 6 0xc4c95945a18b421cdaa20c42b0c9d50fe97190b7a16e4dea995c24d26560b1aa1ec43709e150ee1058104a3e301d48f853c988564f22a1cc5830b0a145c3055437a12650d60308254a8671cb4824875c885314e423d842891171d8c44554318a721bfaa17c779105550b642f85bea857016c0e454299c9e424aa13c6572126437e03090df08c93a561d08e9507393ab60bc8eaca84b0c4c95a54238be6283aa10c62d2731062e390818aa83f0c24137541d8d8242729ccc4811b8d31c69cc8c70a83710cc2785419838a072407d80b0a82f053c8905415803e00d42324c7198a2177463851f58db248ea755c70b23e93a0675587fb068a1b8436d8e80985f1a34617477f8dce1b6c3bf4c2f8d2e30baa09c63304a94c062f980ab26015046a058972a81f0cac3898352a81b17cc3859274a817176c6485409848a2a62a03c7111669501618983e0a8072bf43478b32a8032ca457c858d16214ffe5a884c3181d4ff65b6858d16bd4fee2ed8c02a7f3023401193f2a157176c85553f7a7de0e6a5c6c70f0e261c445c650bd8be204cc85e923103914fd60f381c4a29b1c048a653f3873a0e7c04793eea7e30234047839ea7df0cfc1a08036a7db023404581c8a37702248dd53eb8416072c07c817ea7d318cc11d50b18e0e42c2755c8a71d554f9e1cd869b0dfd4f9609487d903f94f8e959875ca7c309141a253c98a5e4f229efc70b20b54f760c485c0a6574cac3f553db848a4dea9cfc73d273d4f663168658a7af093483d53d5a28e4f4e82a889d0dca4b32960c6db25814f46993872ea79f0ec43be53cda4ae3b129e5c6ad1b294f262cb8558a78f2c142ee8b1aa78b17bc055845d09f54a7e3b5929ea7871c0474053c18df60e6a9dfc33924e54eee850887706924eec32753bd8bc614c42ac88ef0832017c23353bb885604842af4f31a1a2062479849a18e0e26829dcc3b720c94ede1899064a76b1c243b1905aa76742849bd53b18e0e21ca3bec77d0e554ebe19c83a2a75b09349d5c3b71efd4e161869384a7531ab443950d58be643529d3c5db0bbe316a9d2c5db0bbe2c0a418c86f10614e8e355843924754e862f99274a73f14ac91d4f018656224c780512d887244b29cec6db06894e6e2ed8b1aa733176c2ef8c58a72f176c64952498bd6185204bc707012d15469248550a72b177c4434815902a226a9c9c1f91d614e4612691398c461c4489c477b86561c643bd538f876243328bfd17f0da522ce2d288b2a3eb1c948fa523b8e0a48ea9c6c24d259f4b3c8215375875206849ba538b8e4a053c2c153898e4a053c9315387861a41929c2c1f907c94e0e2c69042a7031c643818685229d4dae388936aa6ff0c34367537d849a4dee1958344a597179c1d492ca8aaf155c3a453798ec61b2a9bbc24d0695154e01a80210aa54dd62e886ef0ead26864d08748a6e70e9419c83c30739154e21384190aa54dc69b88348a5cb0c3416c524ba4964b929b8c6e70a9d4be689692f8a6df1454368536d8a7e069c2e8536b8d0a1caa9b4c7f90ff6214c3a486df0a9d4d9e3558d94a5374a6c2a744b98972015425e536586720f3c1cd5079a0f2192a967c32b259d4d8e39086fea6c3024482085590ab610640978036a6bf03741ec4ee98bde1174774535d813227229adc0991385261e04c8986a6b30edc985535783da0f5a9aac1891d094d4e22892d4a6a345f4396534f829e480a9a6c717076e1d729a5c20301c14d260909347831207229a2c7690d954d0e3908682a16b42d490950a9876a451c8549212a19f44fc8679146a683109c99fc41921254cf611c822b0cad4c2698488c0a67714ec01b5339829e160299bd0b70eb94cd62288fb6a5cb1cb444e87f3109e4b92999d2cf0e5d4bfe39d92fea6632274395532f913a1cba996c62d265925ce4b9854ea65b1c6c33e532ba1420d2a994c7f106894c9e974889ca64b00dc1a0888d8a761bfa246c48d111942ae29590ab1cf94c8e2c58580a15742ac2a45321a25a227298fc6f923a14c760a8853b023d4c6e3488610a34b03dc8d251d98d26476298cc02104b54c5e3b4861a9d731c2475c53159d0a42d484b53139da60b82988c8bb0e594c3e1da8bd68eff1dfc2a4530d80c213ea229c45309f54aee95d9042a6173b3c8215309913e451a983c7010e0a2c5a982c1e301c14c0e190926ea603117c27d52ff90e622748a352fb876a228297cc89d2429242604c8908a5eb227439452ef830212dc0be52eb8aa2491c1a549ad813226b2973c3bf113245943ae52e58a964a6e373834687231cfc1c8514da29a1cba567c70f0e262b3a93cc3831ae13f760fc8fdca48717b493c50ef8e2e43ba7dec1d51f790c5e0ec83168577076415d4f6f81e23dba6cac6851b290f9e07383e69cbf03c494d4e519cbe3942844c5372485130e34684c29173077c45c4f9d8e764222704c08b1f3936760858e08808b01146ce419583b606527f7c5e51fdd49ce38692728b63083c2d852298a1a48a2904c0eb2411487e17e921ea313043c8c450138752404a6bbc0eb1aed0a5e1778296a0e703d483948b5807622d21eac70107a94b5e2f392d69c2b07bc70a52d58be64b528ebc30923ad4b8e1db888ea5c307d48b34ed98bce3b62457c069115d22a607288a8a4fb013c93e50578602415a96bc1a10ba54b2e0d092c78ba2) (ReplayFast.packedGroup 6 0x195c11e90930d6624c486988fb127623fc4bc868d12e124c649890d29257424c385949f1256401c869ce4f207e038403e943aa00f162c06a860b06b124ae849892b0962401c1c1900aa11f38047ea827f1f2540fe0cb812b04060702495ca2d125601bc03e816f02ea393c07081970381401e385807512ff393c4acc7250a760cf437f492b890e28b44ac817912552566243892b0da628b43a6817303951236261921d091a3a943b192010da52246a53875c891b1c2c1d786bd0d76130c34e82a3053e023c148921d0c5e0abc44885f10eae1b24849865700c2113411e82d3251e12342c5894d1ccd1236226808f12b225fc733806f091a26fc34689c29ccf17c48208037025e156a4bfd02d206a10444bf49598be215540e581c903c6412c012820b01c1224638583af293e1af435d84c30d3a0a8c14f86b3243a18bc15790930cae106c169806108ca105c2059201047a423c14888911cce42dc519940112b2401c47f8bd0a00f30bc47f90018b1a2e8a4acca3305221b4c3a6900720022562803d0d3216d399e0308465082e102c900823d211e10ac148897f206e1b4c3a68e6712a6400673d816b02de071c2468189174e4c5457e4e6798e21c3c81f49539cce3f4c800900701d2138427f8952a07f4bf40908e7aa06f40dc627868f196540de617900309e21a3464e500390aa214c3fd88a5207e2caa73dc1cb0392080c825497f9cf63fac816903501d2141c4a984e1206d2246138806108ca105c900908f08560a442c586d30e9a25fc9ab904b0192080c0f79003239e0e0c4cf8890a5fb1cb497e8c2e91230e0c4488fd51fe63c941ef8c1ca1a7434ca5494ab8bea4b72519ccab146631faa54c14f2716160429c8484a2433ecc30581f32241052e0a5817ea94f4d341da8b40a92b48846535469840607da86bc72521ad42d65ee9315166d12be3979469095e5252701c0af1c05224644890b4a8bb053c1b750d387aa0edc9fe50b798222fe42c68be2946716346214891912228cc45f8807216e2dc481e8bbe94674d345198715171542de403884f09e22f2481e8b7894674d3485b875c912348545198890a16b304485a9215113a213c2788b4f24a62e5a60ecc1f183a2fa46008c0b095e434aa06c3b5071537be7be92a11bdd4d2e5ca83bf16994b1e1db90b7876a2d1a85acb4d24a62e52801c1532005422640088c09467503444e83b5109e2cf42788b3e822b13c45e441138226045437f4a2da00a25642088ffa934b082c9a5499fa58e3df41418dee92ff071c0b681c88723177c1c84959a00a3fec7ea8e692012141c07484e112a7131ca2e809e929b24249ae8099130e23fc4af437186f20dc40a5815f02b2412c0e0492b9c3e22d473d49058bce173a47fd097076a42d2261c6b3243a0ebc317870b0d4e024428a90930cae1064030823d04a21aec35f8271120a24ac26d85e70eae1b2416e84c3014600dc070819f0a7e18242e844c38bce01bc03a80d507ae23ec261949d11fe24c449d894d0d1a254a4a6c09900ea01bc4df894d12e1255e3468a0c92772694346899e926328cc3468a2c91ff026403a806f0bce23fc498893b12a74d6c4bc894d897a0ed47568189114124ee96e85f5211124c64d28959124b49348a348ff80ea01bc51989c912fe12f4196858b2665130e1c188ff124a130c4988935a16e4d32498c94d0d1a254a261c9a51276130c4cf492b875e17cc1178f40924b28cc4ab84c314592416a118a0f0bce136a47fc0711fe63e4c768834f126a24ec1da895691f723fc4988905124a0ed491088c1113e2004a5388fb293a0dfc495868d267d529e19994a584ca4242a51cb99212e1fec453872b228e1c4460e54a18e16527e2f68fb8a93b01c406a83d706dd526e05181c6a93314fc2e854078b1a2c6299fc72b228e501a984c3b31efd4b1e140828b1bb148761d7862f054a1a8c90e93090342179c963839f061607d41c45309a61218bc15286a30d4e145499f84daa61318bc15286a327be1b247a052dda6124b72a4bc39b0332459aa4ad333163151a69998b22a81b0edc448521d8e1651a4a0682a50c5e1a9c351851529220ebc04884db00520f141cf81990d7e03821e2c3c52439524e2f69086a9230ebc051831f05b950b629585db2859523e390867ea91b36a41a253d5849a4f5246dc09911b5522e0d085d4a9132aec1268b32a90f083c30f54858bda0ea47dc5483841e51eaa40c5f5249d51fe17e83d8a8fb0edc1f0546f887251ba923d24709e151ee2cd894ea8f317fc76c5477875217b4507542da85a22b2a3ad2b10eb951cea3985db0bba3152a39cc750bbe3172a38c5f5262d51be21b8c26a8db17c42ad546b8ed610125bac5db16e951a62f39274a5831dac84e84089e674b0432546378e421bfc31b8f32a8831ab4a20546790961f42740c7031d0151962958f31913a226c43090471e6216fa988c70f2621518e1d481a128c63b62a20c703049a208443b90a106960d1409086e52882157aa31c6091d2951863f48818a8bf457428f4e81849a3a02a2ec81f0f1d3c063898f00a8b70a441615459a48e153aa2bc439086e308aa2ac12128994e5e9cb8c7ea8a702ac3075451849a512a9d9c24d2765513e0c481c4a89b165c431544b84962932865c5a521955126126944786260b0aa22c7630e36510e1bf8732a567))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c5908adf15e213c41da8855103a535a08ac3a9031a0454124c3b529a904561d48bbf022a2f2442a85db21560c4c122881d1cc24baa0c6cbff173a400c9238c08802f4c1c39d8a9f14962aec5378aa911e623d47218715065a176c9cf852b09e2063435886e910aa18ac31487fb002e092484b43f5a0da133426989d90e16527c387872d113a213c4d68f130d661afc1fa8ecb28e1437e31790df0cad535612294d4a9eb0ac41f054ef8b3e17fc30c54ed8e7a1cfc5e554d3a302530aa63cbc30bba2ebaa61c6bb0d4552d61589212a95b2f4459494ed11fd528e1da88ff25f6425c14881890fe21a8c2e890470ec31acc2fa8760a7bf533ca7794d1045653ea1b8d0bb06e11136230844d0752527404893df27de53bc0d083a0a92b0a4490953df81220aac9f790411cce30742aa94c6a58f18bc35d86a32567415ca4752a1a99e3a9281bc08d011e0e82801c24515e13ed61da94049f6331f42ef8c649ca704c4031437186e24d6ca75893b0c5e545c32b9093098202444f784d3099a08f4a1b842b00c2460412a86a304521aec35f8e53272e530ca7a8121031226940e04e538d66394c7d88c111f6a4b1c7eec3b1282d3ed6a8c8c109f6329bc53e94ad076a534a729c3a907360e841d88189292a390c9598e529cc30f9472cc1891fb9394e5ff90ab1811390e54f90ab1551236e4c3916b11b50af67288fb11cb20af47a14c2f98fe177c6334c1d812254025f0c60b1c2a26be0fa839c91231d3c36642b791223ed473082b71e9d224644882b1057a396a448ce5305663d123bfc3b7076a293a257c3b507190dc69ef94eb127618bca8b8657212627bc11e8e43286e10ac22f84d304aa460436986cf04521d3c35986bb0efe0ec41cd8371206e400c25792a1065a26ba1b8c3b1085608f4783870f1136411c5f0837111212f86783889d109e528c5f084f1185d1dfe8039397183a40dc39784af296a1dfa4d7cbcb09e22f024d6c9ad013213c44d755298bea3b52a90c0c501a20c9a3bfc77f154145f68be8f06aa3f4bf49385499833e5262938c53724e154468f285d2a7ff037ca8853dfaa0e18bca8f930127be1b2432b91810d454f7ea83951f127653ac317952709f610ac27b84d3214e43d49ef952327fe195c11e8e43206e400c82592a1038204849e853ffaa0e547c49d94eb0c5e13dc9ef9523238a1c2c3ab84d327fe3c1c387889b208e3c4c35995211121549e17c82ff0d454ffea83951f0c5e4ffc36486570d464c048c053ffaa0e547c9ef952327fe54962699516aa4718bc97986bb24021a8a9ffd4eb2a460e0c8d693feaa4753aca83951f27be4714317893b2a43195ca1b8e4324660dc63928370aa3f18bc385951f0eae1b244f78f62aa3f0ea4a59551d85f20ab2a8dc265180d54669599494aa2f18bc32b95032939542e617858d0d1a30fa87ac0db21e952cea858ea4a38b52cc8e25515a9de544ea89918097c31a5c5f055138c5e540aa88c0cd064d48260239208a9d71dac1d6870b29d61d5aa1bc6fb045a50daa75c76b29d6541aa87c3212a1b1dac369550b8c5e27bca67550983da412a721c0311c85541e31785f30bce3a94a779505a302540e0309092aa03106401b54ff89b6144c2c054fd974616345dc54fb81be0ab2a7cc70f27fa451c195889d113621843fe835729ee163473e8c34a9ef099463d54f5991642ac64f54f3a25253c60058834a9df18bc35186a70d7a53462a984daa8670c84170493ba8661dac1d6870b216650cca6894e90be6196c02d893a822b04545df54ed9562091459454d1a8661daca7485e70be65344a75c3210da5491e9239096a9a3016412a863329a153a63b583ad25bd109621284daa9a3460c02c8255006a534435354e78c5e130a3fac7f5068916ee40388930b760e32983c707260d4c5e98b94af0c3d53961838270a9c7145c24254e186f20e0aa6fc197038a079408f54a3a9462baa45bc717116d53765ee83b3171d536e0fa860b01be0f5aa6cc3b507c5534ea6983d5292a22fc46187f3103a535c84b8bd0a9af501452554d39466534c3978abd166e2f74a6ad405226e425aa69c89d114e1fcc40e83e129a6425c1898a70a9a70c4c52654d18162033426d54cf8c5e3d8c353822b294d533626c8f62a86718bca199092a28b4dec8a288b6a997066c2e854c99cce04bca63c3a902c3067408f81610389265e38789971e0d531639192fd0dfd25e69638978a9872cdc9758c8aa9830ed459c54bf826623baa5ec03d00f14a8658c84f1164524c64988dcd25423cdaa5dc53112090a36122828ca81342dc1da8bd0a0034004a0454b9848a425aa5bcbff076a2efaa04cb112812425c5dc411986ea046437f54b5914e2074a0254b3819603241eb54b1892612b46fc54af8ac615ac83a488d8e4a2232a19c92b286552b6544868f1575529e35386bf055950cea19805b293b18bc35391810cad4bf619d92fca87701cc06b949ca673162c99c4def94d60ed453c4931926237baa19cea505a6194c261c4c30d454bf619e8036a1a70c2413850078e1e50ca1fac70f07e92d5636c854892f32e741df8b5492e3067c2ea493b88ca18c432b43918e0a0e42498c28504f23762495d0bb13f923ee0cd8203038912361d786bd0d76130c34e82a3053e023c148921d0c5e0abc246865724020b4c445892b04e2) (ReplayFast.packedGroup 6 0x536e1848274a9af0e942e885d50a2610641e293f2a7a7053c0c24f33a7a61b5c79953d3a7a61caa780c7071e01534e27f85208b431c742d054d18bea4ad2a66c51309b5532631a867ea97f41042ac536fa6de1af435054ad89b2173aa54c53b0b0951ae1d5832128d5528e0308c1ca28b1c5c8a249a98e2e26a444750fd83ce43f2a4ec7510ba1526686d8272945b00f408580ed032228b403c548b83be3d2aa18c50b2521509e2809290a813023c18080e0a807141c2088472a7fb042c0e7819084730ab411c86a0a7f307547fa47a9807a1ea29efc3f307d21d5a9d4c54708794e9631786a2936b26d440c4f398bc63ce24abc1d312ad4e7e3c58078a66318d4757502b8342285637e839c9423179c0d083a91d5928360d08a0987520e724dac80713270cb41c6496986660d4a4abc0ed03f707ec8958078928f17c484c49198df61bcc1ba40d981b2284404c888b1369239619983b306a503669cf8a0d0e22255c9988875273e2834388895700e601c450a872b1136411c06c8a09236223949d285f525ba184435983b12606264c971902a81b34e7c4ab87f30c5e195c11e93a50e16285406c80d50bea182c96e86110d663d8c2e293a9128e49c448c8339212e25a29d4c70b076e0efc4c9927512d14e9604c89b500ea01c4901539f80ea01cc6cc4e99874e3a629aeceaf054a4f0299cc4551f6d4cde3a786c905c14c8e33c90d29cbf140472f454d815e1532704c5e7291537160fa8e088ecb0e9c6e2404581d201122d8c7650b6147be07391ee889b178422653178bce526297bc73b29d90f0617d83c093b71c1c4ed479b83aa1e6a889c06b222543060e790c0a5d701a497b52c78942010403c480f9cbe125483f813d002600144075297810a43ca923c0532191474638193a8a1bf120485ec5a309790c6618f831901c142d62ee8820a157017c2324ecf9d9e1caa801c2ff243122ee45d921489f3022c04884f8a003023404885d49f5f05441ba4f73a5fa2232746c6c11b8d1bd637a86f7023d398605284f69cb30ea4046808f019e03441c493f89c874fbc01b812b033a14ec7214bf781f202c20c6c18d17da177c5fb47df8bce1f7a70fc3b515a128b6882878692a719dc37f494d875a08546aa493b8bea1862482c1f507ad1f7e48285d50fbe07bc07048db8e461a02246d3ef0919130e9fe8b80802f42ec00b448d8be24104a648036805318cc1288656802f005c01486bb0d9d00a670f9523002f53ac00b80291c3e3a9431784c3240225321fac33d209500a6a75893b002e0ebc2468e1f1d1a0b84129823d05ba08ac047829100524d6c157862f053e236c29b8e610d7a1a748498e590baa105c4a98189145a0fd485a48db802e18bca7589ef11b5123600b8e8d29d61d342f3848d0da13a3600b94eb1d4a0b2ca734da7a9ba307a4a6ce03112b1a7436740298052387c752801704a2094c11e85f3075e53ac49d870b0c5e130c14f875721260a44047844b129a00dc0958f3b1eae2692014c93b29d6005c44a8e1f0051254e1c18725029e16140b98da680530ebc7528253055e1c2c31784c3053e527c84989ef011e480423288db23c61f7c014840b082e066c4d280e1039604140b8816f12a6542c5164e619ec6533426b8e598a6e00dc4d2819f0256052494b811e9ca300dc0ce93f29c87052408f4e1fa43a005a4d6c33921ad225644a8d20924f1c94a1848f78256474244ad4eb0bce005c44a841911b5225644a801691e73dcc70f827b1f5d236e2468f62912b11941298ea4802f005c42acfb725e618b403094d2822b0ed499b9096802f04543b480170b16541ca4346b18d7e549c36846598d7e1a8a28ec5f5124e0f8a226c5ff1da90dc69d28b0f0bba2c020c6c5db0bba2faa08ac0170b16541c08a818d089a28ca0c6c115002e162ca83844d022a18bca8b84d321260454225845f29d60dc449d9507002e063485b940128122ac428e935b0b161c2c31795170122133432c92fd29522234a6d860b183a505c87a82291ca252b232cc3d3070628bc7f684911fe11476a6a8ba6831b162c0c6844d88b6147208ac017022a42ec519411586e253ac00b858b2a0e24ec08a844d1d1a42dca00818d0a6e18bc32c823d29462f420c6d0b72802542c8a3889d114e1fcc403881d031a4002226c115002e162ca5f90de822b04541b8c0170c5e0dc4849845f08b652742698a3306e218bca8383a9002e162ca75893b08be116c225949d2802024451784cd089a4d6c9f78be1264652a40a4814d183a0aac35191670735113685b83a92a16451c453881d089a071c0fc83e311b60ec49f9444daa1628bc26081891c2a4c8c09c933929f10dc6a83893b089a06841b8444d8c5e0ea40e4844d0cb2423444a444d8752017ca4e8553217a11921b8d5070c5e424c86f8461089a527406c94d0802f1c2c1b89485258e005a315d0c307c118a619684ae831b433c19694d91cb212ba00bc3711276005c0c6845b20d5063600b8371031a04cc47b4017802e4d741b8862f2a0e24ec31489d920da4c04266870b0ed2195c8bf82551d964c5a314c62f284d005e85d801687eb0fd431494a3280518a65f3868f18350fd65ed868f174d0636385949f0752045631793df0cad005e317909306e21c2ca4f950729d624ec31f842b21be137483684c109a60fd41d48017022a)) (q (ReplayFast.packedGroup 6 0x53826a9c9e90afe0c64302858b0dd61c2438686ef090e0264a0081e50b0a160c28b818302ea33542558d88844b042409f421f843e08941a241838b1604843a9818301fe49f4ab9807f1a76006c02a8d690a8e4c4c84f44bb8af212ea4f4c31902be18146ba476f8a0211da2bfc20f06310d5e389890f26f50c662c595690b160484706817f029e162c0908e0d02fe27a4384818707060d5c2bf876f1aa61c34a00854700e218143a8870b0ea6473466a81cb2a8a3cec05481eb050a11f423d831908d635828e6c58b0e1215fc38694011c1a12f26a9c70b110b2c941238a468edf04842c58e0d02fe1814385814f2af2162c0908e0d02fe061c1ab85470e120e0c09087510e161d4c38681cb2a8a3cec054876f007a332c66091cd08d515fe1ab85470b160484706817f030e18143a887530e120494aba838303965514ab4857f2af63cec054876f8e161dbc6a08ccb05ae096c6b0822904fe354a3b7c3dd0e161d4c386846b08c600d4243825b110a0fac3b782d8aaf71c2cabcc2571a9915fe2c5817f2a8a07ac08b87530ea2072c4f48709030e0e0c038874b2af610142bf9578aad71bb4ab5457f8ea21bac37887530dde0c64167839b2096181c2e785110afd55ee11e870907061d4c1f595791cca0b62abcc70b2aef092c1228aacaaeb04842c58e0d2adf053c0bf495785ae095a442ccc11a52255c69f485b8dca0d121abc58b024238340bf81870c0a216c4428356a13f0914385870d2add0d5e03881390e161bb437587530e961c2438686ef13ce31f463c8b11029a053c2bf838316da0cac389917306ae0d5413094f707624d0c202851b0632555454c488590b6162c0908e0d02fe01c409c81870c0a1c2c3a9874b0e121c34237814d029e0e0c4f48c7d18f22c445b6871306562214241917306aa0ec484f488598f653dc311866d06ae1e04442485b8b160484706817f0e961d4430c85791c1a181469a8cd51b0a00f4076849910b601e2706c6051a6a35d40b18d151c1a3622ab9c70b00a6096c11582570ea649f47d582dcaae31bac3778584aadf092c54d556d8e161c3463c824b16214dce0d09372aad7144c28d86a0aad31d444a75567906211daaaac6ad2aa9559610a8618aac70184505556189de11aa6e1c0eb280613846e1541d83ba3d2a9f5c10305c14b0e07892c68cb31bb432c50df8e263b3a6fbc58d18f1320604780910d4d289e3a586cb22fe27c437586ef20e2038428c857e94171c2c38691da83cb1bac37781e903ca160a4f4c6f10ea627a24f8c6eb0dde4b0a4f4d03709c91a0680186ca8c0b162c30286890d261a544f881210dd61d2c38486ef22fe1b2c36986811456289c4f489ed08fa146c2bf49ed8ea21d4c4d280e101fa072a340c74b0d961bb46fb90df0d8201f434049e98dd61bbc0a6820313da160a340c6ed0dd61bbc24085850cfa1a040a7814d13d127c609087091386271c62589f10e9645fc36586c1134927c63a887530e961c240e5927d030e05fc0a7814d07061b2ca0e86d293d31b0c4a446058b1627a43a8870b0e961c24302858d290e328a302c70b0e1218144f88c4693eb03e425e49f18e121c2c3a89483194527b63a8875327d61d2caa281ef20e118162c581210ea21c2c3a9868d13da27c42bc8605187a083c0e5927d02fd181603a858b0d1a1c2c3a5848119424944ab0860520e127c62c587510e161d2c4f884810c2a32824f8c7510e161d2c61e820f0c3127b62c587510e161d2c4f69487187927b637786eb0b1615fc2c281f300e21d44385874b097a057430f8a0b00fa41c24f4c70b0dda1bac3a587090e1a1bbc4f889ed190627a43468697190230b4ab1956493e31bb4375874b0e121c3437786890d261a5464389f113ea30c424095658b0a19f42bf81f30a361b0c07086d3020212f2ab1c70b0e1a30b42408c80aac31d443a582170c3d557e2418580aabb1c8c1bc555b8c6a1a8aaacc24b12491b36a6d91ad0d99555e7c98ed1069e3fca972c3b3207a0f8414892e4a1671c341d790b2a4170cb49055555849a3cca7f0c01f1fc1554e1258f329ee73dcc01b50038a36400a96bc4d325ad55461df87130d1a25a44819146a5f310cc2ef86ab0d224be24d7c1ef135d3d4e29b842492d309944b44c598be617b42f38c589be73d4c6f98dd29ea7554413f827b1ea5554679e82851f053b860eb81db1dc1379614382791bc937ae1148deaa7ab1c3c35693d4aa9f14bcaa6c725029e1612aa5c70d0bc61d5a9f2c10903a24f92a5fc5f1297d2fde0278bf6aa9329b41258a3a9e4f14bc793438b877e0ccc1c554c38c6a530aaa3c6bb1b2555163a9875103893fb67f686651f09550e0e980f50f49550638c826511c9205e81e83b3102d3f56aa08f5f1faa09e47c95541aa820a1c13e8f7caa833d1c1408f36aa7f17bc2b0553d886a36baa9dd2b1125d54e61228247165d28e651c8acb048a296a51cc24b048e28e24a4c94901c154de01f8078aa6b09d4138836321b50a9e36382a70d4554ce1d681c6aa6348bc156552f8a26172c944552d8a264a2242dc78b10b6163aa95c4110a0e11d2a8cc03b00f1542e00e950a871b0ccc1c6550b8066119a8dfc1d1237e04eaa83c8270f315406029909304b553ee118830104dd53e6248851e906320c435c54ed80d201ac1ab54eb8d0a19b2a6ec4d31be1) (q (ReplayFast.packedGroup 6 0x33a66a1883319d1148627f87850f1a20a442590731ede14846a58d4909ba15a46f98d4319d346a46a6865d0cca09c469b43ed86360c84157842b00820fb467482d71a8e128403c87890f1a21147238eeb1a89391e16b8d47059e0c6c419884b20e6352c2898e4725aa3bbc6a64e478b96391c68c4eef89b6161c01a840b1a86530c138850108ea199469b4e47839e01e43c58cef8f9e3e82674c2af06420c6c1f6804108561d443a984fb1cee33ac66f84a10596332c03c878d109641cc6778e470a363bac67484db0b96071a775c4df29a539de157847183ca22d21f6c0411a5234c48ab84a119ba0fb42384e59916a337a3acc7591851391e37686a29c1b35341418d369be71c2c386801f23a937a6385875306463b4c8de808b23d50fb61f687929bbf4c8c3654ddb83ba09ec6bc835d1aad375e38492788fc703c43f14dd5830633fa6e8c18319f5373e2d1807e9b9b05e40b58cd1030632e26d5c7090706331a6c1c7cf1b550fb63c4807883cb0c8c24381e51b9a0fb46c48d7d1b06126c4c18cce894748dc91982de87db373c2518dcd03ca121c3a8870b0ea61d2c38686cb199e35f41f68463141637426e7c1e51b1137360f28dcd094e36226e6c1e50946333a6c5c709070635d2665c035004248e2251c1e5090e0c8c03f80551afa07946c484a31b0e05ec6b741e583ca127c24e84a11b1633540bd8d7483cb121c6e6927d03ca282c6c084ad1995282e02d8a0a83cb079424984ad199937363a586cb090e1d4438587530e1a373c2318dcd1ba313dc34e82de9b9f360425684a9199635fc0bd8d689b9b1d44385870d08c6018427b8dcb883211a26e4c6bb299136e687892eb1b6b004c2394d919b223d7c7c9827b1c0136466c8828304fa37326c8cf3705123762518d1ad29f6530a4cfc99f211d288ea1b825693f30ed41db8b409247182c2d280e0874737cc4fc89230745287e1db94c094372dcc5e083b3180127e66f98287051209f46eb49d58d5e0b1a4d8c73b0e7e2ea24d1c6ab1501267638f94429307015403f497593de118a276c4ed0b8a54b2011d09f004525be297936292cf17b4a41495d87624e1a011c08f2986008a3c1c6410f0525462d3894e8e6b1cd437d8c80929327542ee89f88387022c04781c280474944011442faa764b8a011c023085d251622a92c48b4b034c0678091011a5442011c023005e00ac00d802d0b4a222c83e45a58e36169485287370e9a1d3c49493ec92730bbc3ba4929811602340b581c68e6b0e9481b4127805e006c72c4023824e10bc01180958e3e432a011c023019e034c06280d11292025400d802d07b21cd477d832704aa248a39ac7352aa6024404689290bce1752494c5372aa51cd6048808d2202025401180cf01a60314068894905061cd41ec8091011e02344948eeb1ef23ddc2de8967131e0ecc4a24929812a008c06780d3018a03444a482830e6a139404683d91bbe019c048808b010224a47798ef11c8e3bbc284849b01ca0bbc8814929812a034406783d90506008c06980c51292024449c8f991f2e16f424d888b13611cd606880cf07b2023c0468f7b1f3624e477a409586fa025406780d106fa023c04691e71cee1bdc39a492385060a2c1448f34885f023c84f842f143d23b619c90368e6b0e0439a4127a13e049c47680c50036222c03f48f19c4e191471948ed943e023c217c689298628aa093c12711ce0344067842f11da28ac518897506fa0f5c4d183b501a2006c016827104b6376c13e8dce91db10bc09388e71ba2199434480d1019e00b450f8a2312de0df41eb899d076a09c46ed442f824e239c6e880d10036023c016808d0672422c12e842f0cca1a24476892304e23722217c01b005a023c04683392116097487c80d1018a286c49488f1049a09c419383a39b963722093c8e71ba2257433295751462254438b80d1005a09dc03680cf0122022c040808f011a1acc64081270df6141c73b93270746268c4ba83b7269a38346c88db91bd2230c0e780e705da20743ce9405085d2576068802d04ee033c047808d1baa36d464086fb1cee376c99383a312730e1c4ae8983127155d6048808f0d4955ce07584e10a4155a62aa8468aac720b423a555381a6033c6d2860aa64f02548f3c08f011a377277dc08f011a479a6eec3a5073d374647380d1003600b41388ddd04fa096c6e84dff8d26092c993914688b717bc22d8dff1df553861d382cf05fa0e840f680e0a8eb1d1c989c6932aa54b3601b81a727e547363178033054a0d047578f81211614540d384daa13f023c0488f809c1b0ed4a3a94d892af1c2c4ab46058ea21d2c2cf861e83cb33540f28d8887f30c2c35143ed894e12b424d8d7d2ac6360a18cc4cd0d41079624a8d848307079430281831ae907962c589f08307060c4f483190b16048437586ef07da07942c2847d07f1359643a8d61a59a1b943264d5388fa16122bfc6ab1e650fb618c81751aa627a4302870919aa34546b2803d021203bc1f6418393d215fc18c86050b161bac384870d0dde27c4a0081e50b0a160c28b818302ea358466a43f98ea21d4c08193ed07f1358601e8605063227a42c589f10e1215fc386940103ca1bac37785830b0a145c0c18d531a2a04246c480f107db01e43c2910f283a04fc6bd834d07da0e0a1fcc6eb0de21c2490f83f9236a) (ReplayFast.packedGroup 6 0xaee17282ef1e9108d628182ba82fb4c8c11a86a682b300d411a865708d501de03b815902fa32fc6e68077198e05f60be8159062e05d40bd8cf7030634ca18bc1591a5a0c5c0bb8d70862f37540bec15902de05a4696415980ee1c24191832102b20d341c18dab00de05f4028815700fe05c468884871bae07446b780f51f421f44425907306be14942938d731ad613f427f84dd1bd235b414bc6090b0d05f6190870902b20d341c18cff055e05f467280771b560a5c688816513d2375a14bd1ef03cb1e4c88a8f6082fb0c843848159069a0e0c67f80771b560c8c02781831b9e375a0acc1f900ee0c84157815900e60c5c0f28dab199e32ec07a81d1077a05f465c835d1b7604244578cc9196e1ecc16782d7223e331466082210e720a5c27e8503197a37a40f78cd2877b0c5c03b81e51976333c1de84a302b10ef60e880f5036210fc65e41e583ca05c40f281f90ea21d4c191914b1b9d0c5e0f2807702ca0fb20f2c1e5077a0c5c0ab8dd51ae124e623f8e8c862f1d2c0fc87510c3e07941de81590dd61bc4191831b030201440af81c309460b3c0d8908b062e0dcc6ad8d1f1ace0e1c5a043178e961bbc49c82750d9601cc18b49398e961bac37786cb0cf21612251c7530e96128c494c6bb0d950ef60fc83bd030907960ac81f900ee1c2c37587530e961c24377832107060d841ae81e5197605fc6648deb198224a4251826b1bbe1612494c2af059e33140d88221141632f20f2c16f02b20c84384838306c2079467981d11a0637040a041e582de1c24190815907060d741b082af0306344c0f28d79115e0b3c16b87b31aba352488f822105de0a620afc70b23a5056603b81591986057c6ab8d5102de37420afc17b1aa105660ac815f07790fb60b38cc6877b0c8403b814f1b55057e0ac815702c633fc0ac816502c6060c6b84159855e05641de815f07da05ec6888dbb02e205ec67f43ed82f633920afc15f2ae10ef60af815900ee1bac3788321055e36ac65d8ccd196e0dd40e880e71b7632e40b98cd102821eec4258ccf06bf1404248852482bf056403b87510dd61bc43a9870906460c84157807502be0e0c1bc835f197632dc6dd8cb9125205cc3a586ef062e1b2a1afc6f10dd60c84384815902be0e0c1bc816f02f60abc0f281830e9601d437783230d96341c0118317a42e4e2a0f2cced1a2636ec682415f83f201dc3a886eb0de20c8c19082af06ea36ac6728d111b7633fc028807f28f612cc6b784fb1ad2139c5b3415983f21bac378832105ae05640af86f10dd61d2c384832107060de4365807705ae079403a85191bd207b418b827d19a90c5e0b7954483cb330493e84b502de35240c18cf882b30b5c16780770dd61bbc19081e502b209f48cf8cc082b333546af8d151b1236140b7808705da074407a850102b2341a0f2c6eb0de2057e1ba8d8b04fa34ea0acc1090ee901de0ac80ed07da0c84384838300ee0d7c1ae834d077a0c5c0f295370f0a443c13d8d0f115e442467d81b11a3505661f683210e120e0c03b835d02be0c5c13d8d2a80ef057c18b8077051234d203bc3ed00ee059c0ac8317051234520acc0ed062e0c8438483ed07060d340e88cd880ef0ef4167831700ee0a246af4077877a01dc384832107da057c18b8383127205640bf81b1069a0abc1108ce101da332a670cd2f1a16282c68b4ccb8e120c841f68317070624e40ac8ccb051235ea66ecd131a4e282e505910899970c5c11083bd00ee057c0bf81b1007e0abc66e8d09052e1f843c48cca99bb074c18b83210e120fb41c1834d19b300fc0a0907f0f16332e0f2807882b305641b08cca9273057c190870907da0e0c03b81212add1ce6043893882bf0fb4384832102be05ac1c183bd059e0c5c39c8cfd19e606b467a9189070e34041ae8ccb84f633ea505c7b3223e0a5a39cc3ed0e120c840af817907060d341de82cf062e060c6ae8d13044204246ed813b0f66447c1678d5d0de20c6c15781ad2116349c14b90fd1af10fb61f68316877b0c5c01f832103ca0ef407880790f0a443c73b8ce50e120e0c39c834d19ae282c0bc816719ba22bc66c4a0b8e72335c0c18cec8e731c241c1834d02b205ac66c8cdd0a4307440a043ed851235d21dec1e5055e22d4675431783ca0c5c1de82cb07da33c4a61923305063382238c0e50e710fb615788b4877b0c5c157847119bd0c5e16b8ccb062e0ef424384a1141635021dec3171996148416b82cf1a72021c1f68323063606b40db8d1919f200f408580750116019c3a586cb0a32400c03c8e491cae487c6a58785039a343469f8503221e1ef441a818f077a04ea18bc2d71a860c6c1f68521199614041678d3900ce1bc40d681b71a32422c67c810b062e43f469f4d378e961b2a674c4df1dd6339e6db884299970b5c6a3452185ae03c46a343ed86360c841f680ed01ca34a48ab8cdc87db07941f6870b0e1a0c6c19082af0a42351c6be9157059601846758ccb25921ce2290c3ed055e148472c8ce9116a339a674c70b00c2096c11482af116a33841418cf08a430fb4385870d05ae350402d852108325582290c3ed05ae350402d82cf1a72021c69480670ea21c2c38686ef0636351427f852100f2001401e8cf9036202bc68c85d5062e118c6f9846b039e34fca3d841719d21f1c3d2819105e216f46a78fb31a95)))) (q (q (ReplayFast.packedGroup 6 0x7e409c818903ee335c65c8ced1b1a1e7c693c5051c711e7e0878085039a036c3cf4ced9b1a0bc417b82eb1c5638c47168ced1a4d34ae1a6826e99db43941e79200846719e41198e3f1b1a33961148d26846708a411983070c7200b400f8cd7198601fc6958e350ade11fc71f8e6b030233b47268ce49a5718e42378dc69a4f0a2471348f183ba33ea0a0ce2119863894688810105f60d34138865d11e201fc2438d2703024bbc25a8e331c7238d4206850108ea20bc83f81409a4f040403f82fb04e20d340bd8e3b1986389471c8d1f090238d268fc0f50a42346e1af884b0f7523c6661810105f638fc011807300a6015447893d91c6638bc1ae835b1c6238e424f837b02f601ec1938be5189230f41da861d0ed22e9483883a7135d345e0818e569a2b13fc689c40f098d1f5e2808845105a4a423eac41108e900360ee8069069e002c88c87750faa0044134400b801600343eb4d1183a2074c71083691c61343e1448e3e902b38e42808503102a38d2685d0ed232534261838cd70062046c68486ff111a1c8413b4d0980620c1c3388cc904ed341e03e81049a0b140c8334d03851638fa680c84510824454a794cff80de04040704cfd83a60ba441a4cfb810e0bbc88c4cf79c5e0d847144cf5883a45d2679c49119e3282c71d42db8cca38fa118c231045238e4280806d1986389416d83ab05bd0b6e118822905b600b40808e39003e01fc24382fb1c56021c03982df0e9e0e9c8388e3d07ae41cc718884b05de550a676c23104520b6c080802d02960b7c8da85191e2533ae2828e40829708c4114814b1e260b7a672ce27050e38b2670c1011c5a33761438e3e99b3330c6c64cd39c6e334634e8e2a999f03dc2924ccd892a12446c681771c75332e286847699930d747174cc58966260a661c1751c5d32fe1408e3e99771e6c71f4bbd88f62112505c17b1c5d25e60118e3e909b140471c48158af238f2408c2851c4d1e6e175866109261404ab3447b905a11da211c27f1c590e1e0b18e2e857b3f244c942bb875e028c0e542b7a80a44dc9f0414b8576052c0fa81e711160adc2cd861c857719e428c8a2f090a108c35342b7829607b40fa81f103ce033c039847b14160f2c1ae83cf056e1be42b285370a761a9c40880370452161c1d886b3030a12cc69092d5238a0aec4268cba85773d1c7878ee51d6a3d740878fbd01ee3d6a15bc14b141607d41b581f124c505f635686ab152d054e9b58815070d052e33c830902fa28bc4458699056e052c3a5874f0ed61da436482bb02a615d42be90db23ad0aee33c851906121a6451786b312f248b416c8a0b0e4a4d941ad86ff24e649c42b785290ae63d4c26e8203057a10ac25f816f177a32fc42682bb1e9e3d1478a8f6d1ee23aec043879a997f32fc1898c1319862b9c5fd8bff0d5a4c4a661c547181a2bac6ff8c10997f21347598f0d1d0e3d446618f4c909b091c1228b24857b07dc0c484dd05b2130415e928b036221345decbbd197521364268cc5197e3efc78d8ec319863f02662cf1f1fb23b247ed8cc381ea04247de4cbf810e0b941588eb71e223d9c7b2879b80d21e6a426ce891d1e0ac474942bd85b2183c090884d057a32ee5598ab1155a1a4c1ea484d85b221345decdef1565213697b884d177a32ec60683b5179932f69878c1699771c14356941127962f3c1da8c0e977b52dc65d93cb17fa0ed45de4cbb97f60ed45dd484da5ee4e5c4268c8b190a4f2c644484d8e0a153c65d884d0d5a217c2e08c98997722b4410885f10a217042a78c7694ff2e2460c83b317b129865308b53077e2e6a530c3b7076a2d0a2b7c56f0aca1bfa3bfc77f14a229841df8a7e8eff1dfc52f83b314e132e62b9857721b5282e33c94da92f319e418482751ffe08cc9914811803e4c8a251c9791b4d11c68218b8887832d441df8b98870f188ca7542b7a45a195a0a5c17d0a32052c26e85871ea608d630483ec8297282c03980cf02fa107c33c830904ea054c991801f13d208a428c8a2f029608d415b95350b46357215bc2af0dde15942b98f5320be0e1c2f990f503ee1d5c0da82b6846b052c0be8679145e168c1578a0b00e6033c0be841f0cf20c2413a81532646007c4f48519046a128c7a9905f21ea1b4a1c3c2af245606ec15b4235855e19e4184827502a60d349918229039a03240f785732a6a35e46a48d271a260bbc15883872212358c40883c08297282c03980cf02fa107c33c830904ea054c991801f13d20d3410e814b03de15a42b995351aba33746bc414b941601cc067817d083e19e4184827502a64c8c00f89e90e4a0d34119821d0a321a645178487039a052c0fb8175197232ec37f856502d612fc94582351c3238146d18ded1c3a36c46cb850301d632f211ac06708e239e473a8e6d1cb6392c0788234997b042439c4cbb8dde498a65cc537293a547a0a5c19b03c605f433c830904ea4c8c5178587197217cc2d1938b02961bbc7b54cb9896a128c36988030dde32e2505c17d0cf20c2413a93230a32162c50584a30dde3d4c36988031973418c87a4cb7807a140c3f14a0b80e6033c0be841f0cf20c2413a81532646007c4f485732a6a1b4c03b880321e927a697e8ffe8947054c21fc7250b050fb62f394ca877b17cc2794317862e3a8c2718e38862f139c26f8e3685770aec79f82e91e85) (ReplayFast.packedGroup 6 0x144471e8e371c72077c044828b21e1001e0a48e210232041c00384fd0a2e144471e8e371c72077c044828b0ee9001e71c803313ca121432e8119051619ec71e85691c7601346c68d03027e12ac71687b920fe052c12f878b1c5201e400382688cf70a2c01989e5090a197429d81491c4204640838cd703be140c3ba80850016388c714811b0cf527964f28d8d184238a40a589539a0638b21b6ccd70a0a0db4720414b8062052c17d89529843175c4f2c13f0f76212c243802b198612cc25a8e251c7238cc71d88bd184238b40a587bf19d504fe0a48e21020e04fa0a5c1491c42041c0a582ff05f60bf417c8e411c5238c47158e3f0cc649fc3dbc7b71d3d052e0a48e210232041c012802b0176038467f80e3020638e46c68e2503a204ec3ba907f00061e2c0a549539a4e390433c8270917332ec71c488d9c5238fc41dc0bb05020a0c7168cff1b191a6e1458e388cf719cc33d86fe899300c4138436d8062475c34c8958823304641b68233067a335c17b82ef1c8238ac34d888c86db0464171803104dd0c7e45c8e20832b19c44a941199c520bb471582f31c6204641cc80330056009400e93ef05ea39040188cd70d36065471e853b264a15ec08f41959c520bb471582f51c821a7471b82f31c6204641cc8e23070a030405e81070b7a06544f287c6823338a41738e2d017600ac171811905e638c401280e105da38ac17a8e410062335c834869b063e25641e841199c520bb471582e71c5a0bcc71882f51c8202dc17181070176335c26483db21fa0f5c1a6833d1c4a0f741f5869b02320db48df8e2089930bd472085151c6e146471a84110a3638f41768e2b05e638c40608107070a0e6471185bd032a1f1c41d84c899e3212c66747b19b1a12ac6768e2d1c7e0a2c3d895371c4e0a0c9198e288f63140c14587b099db340c6c64ce783aa341266cc1dd19b2342c66ec28b0297052c03c4cd983ba01a414580030012001401f813b1c4e1eec88a9233106619744558e350cf23904668c50505ee446223ac475105a21148394c2190e220cc71984bf284e38d225fc487051612fc71e850303aa149e28f84dd0842161a25fc41f090e162c1458e3f097e333c293850509ba390434c858719ba1724713805300ea335c2bb951f20ea475c4bcc2811c5122f61458e37062e534a3dfc51901760bfc4bc8cfe884316d42fd427d81da01e20f1d2eb08e5013671f81e3083e38dc20b8e33081638e427a831709fe38e424f828b1846147c4228825009a389c7d5917883c7145c6618e2529c615a42bc8e3b1c42078c71486791c8238fc011827d1c720a5e282829684fb02ec17182eb04f90a5e0e88069051612a4680852484fb33fc71641e39c7e09f41408e271f5638b205dccd91b1a02ec2438e39019238bc0bd8e3b13061274719414b895a38fa05dc14b1c5238e405d85031c7a07d471881f31c4207bc8c681e31c6a13fc71b828b0f7e1eec425852709ba0a5a05dce39039a22f471280bb1c6207c40f681f51c42463471e91290f76212c83940bb9c720a2c21080bb029638a403581cd05e6308471081f31a0a38f2610c14b1c5238e414582f3001902ee71c828b029638a404280bb1c4607ac0f68e21001a38c245ec14b1c52330c2ebc8bd1b190a2e07880f50515108632e81e31c6a052c7148cd91b1a10842598e3f1c66198c720879703c638d471c814b1c5201ac0e685d71842472c41a886d1082147c26e85870b6a18242fd8e3c9843052c71482ed19a1175e71c8e37062e103c673851e8843330c71281e31c6a38e40a58e2901ba12145178417084238dc27a808923c2053471091131c6207b40fa8e230bae38f42de8c2099b3052c669ce29117b0a0c71f4797810e022466941f78912481a0f1c1e3029a38820f1ce3903c6389428080f5101e36340fb8cf083c738e4280814b03c638a20fbce390a02052c71481f71c4a078e66181e303ce36347118e3101e222f20fbce3901ea346c0a58e290a4207dc3cb467f8c6a1a7433f4797869e38c2077c0f301de0a2e66c8e2483ef07340f881ed03ee3882119ccc91c6107de8c691288297052c710838703ed052e119814b03ed08cea7d8e2b010e036c137801f04ea01a406481f7198601fc7128487051619e41198e411c7238c4178850501ea1e5caa1428b81b609bc00f80c903ee01fc2438cc31c4a53ec715808704ea19740e68e351c7203d428084771b7220bc177907f1c6244a40f6918c8297052c064826b069a04e46618e251c7e050471682871c5e389c02991cf04b605ec3168e3b2a0212cc145414b9986389406480db245a09c413a8e27069a38fc1438e2f1c5a05ec1bd83271c76052c145ce351a3e38e20fbce3f1b1a036c144828b1c4e38bc7169277245a0d841ae8e2103ee389491582cb298533966878e2699731eec41984768f3f003c71584790cba48da0fbcd8d01da036c0fb8e4119ca0a247139277246632e41a6865d1c6a126c3cf8e3d03de388c88487bb20fe20cc3c58079001222ac71c4ce599ca36320fbcd8d03ee33961458e2c83ef363407681f71c4607bc71e850f19da073406d80d5019e019c66b82891c4e38bc11492770f3e48cc1a6836306b638d433986ff023a33d47199197246a53c43c24cb981b619e4916479f81da142c4078e3883ef33b46c681f71c6a1434672879e83ef)) (q (ReplayFast.packedGroup 6 0x774071806729f638ac67d878919b9003600580ef1b1a0a1413f800d1c4e08a47144025819609ba006c0bb019603bc6c6827f04de38a2005c13f1c5203bc6c68e3912a603bc0068d8c800f053c08c80ef1b1a001c71480250e42002a003c0bb0232040c71280c71c6a15e471e81d51c72140c2b88e3b01de36342558e1b000e038c0338141040212045af89b7029508065bf86170297098c41a41419c72031c71a85711c7615e471e80ef0cba1ec2063c007105238e40778d8d092a140416d84768017001c41480bb023238e406580ef1b1a335c012865d250a15d471a88152345001e08c80ef1b1a335c09f8e29004a1c840038e3b0ace436c89e813f19ed001e05d80ef1b1a046409f8e29004a1c843c28e3901c6031c062800719ae12ac00592c71c4e38cc872822906ce33d209fc0ef0bad0466716813f029e38b405d80cb01de363493b88108177046409f80bb06124dfc08c40bb9c7201cc08c830d017638fc01180e1028238fc08c830d029638d433c86ce829704643cd86c51c8104667168e3f01de363408c865d0402046401180bb0cc619947208e3505fe47c208cc0ef1b1a046403982831c51046601180ef1b1a001c05d8cd702320a0c144814b1c52389c71791b521ca08a41b1910d09fa0d6c34d8cf51c66129c11888131c6908c67198e311c82145c288847f1c7a13d418b8758840300947144119804602ec17f80e10232052e0778d8d05060a2471492331c4d04660118e3901de363428a8e370a3238d48d488330f1a146c71e84ad05160464714867700f203bc6c6800719ae0014020803f1c66389c872822919ea0d341b3831e823303bc1418d8c81df02ec0378e3f004609a47208119040203bc71682ff0d820382077ce390402046432e80ef1c6a09a47208e3f004601bc05d8501092604fc18480e10a2a052c71b88450822558a100ce3f020238b471c80ef1c6a124c28081190cba2ef466741199c7e008c08c8e290402032c066883a840303bc71a8e3f023238a433282691c82008c6618e2500de02ec09f8e2d05fe097c71c80e11c6e1404249851b082211d471e411981de38d41348e411c7e008c6618e2500de02ec18494db246e434c9168d111c56007c7138ce101c201fc2438231198638941348e411c72146c71e828b09fa021c0778e3500da1494682884705ca1f3c716820107ba4ffa077ce3f04d239043df8e2d02320be41348e410f7e38b413b8e39019603bc6618e25245a38a403582e7052e0e1c71081d100fa28bc71b84ff1a010a5e17c8e3f04d239043df8e2d04ee38e40778519052e01f424242f99c7e09a472087bf1c5a19e44bc4297882e107c7198e37093e3baa143c053230109de1348e410a3238fc011806f017603841348e410f7e38b471f830912f109a666186b31e261b2c3a681ca846714040e884910466003c6dc4233892208ca12fc51505fe33fa119c1d103c5052e2808cf3199d05067168271045204661438e268167254c012d1ad1c720036717834d06c20d747108cd91c61002e01f827d1c4a0a140818e2c800f001c71a884d001a39040598e29001638f4012802b0232389466190030846363208cc00d1c821e5c34d81491c42046408381d121e100360058e3d001a1a6c0038e350292388408c8107005602ec0a08e2d1c72052c71281d1101e363467f85131c6e0224878414b9c7202cc7148119000e38d43338ccd106248a20a0c0b3027f32fc714400d816638a40038e350292388408c869b02823904333800d1c620bf409f4141816638a40a48e210232041c18583051c6238ac0ee834f238502ce05983011c56021c08c82fb1c5a03bc0a48e21060e38c40ee825e8167052c711811d023605247108119020e00c466b869b016639040ca879704ee0d343ba81dd1a1238c2059ce39000e38d40a48e21020e00c40598d8d092a132432e8477105e41fc137834d24fe08ca059c0071c6a0524018826f1c7e05043cd8e2c801700c40058e2901660c1c695800b1c5202cc18381491c42077c0038e350296388c08e811b0232041c0188cd70f561eec419869b0eea021c044800f1c5638dc23c865d04ee1a7c1b586fe816738c40038e35020e052471080b30f561eec4199115001638a40ef806902321a6c3ba8cfb0f3d02ce0058e29069a052400385f50296388c08e80311b4209ca005ccbf1c5a001c71a82971c82199c17c81491c42077c0a58e23023202ec13480870166002c715800d069a38c471783eb07320f4217cc1491c42041c17c82fd1c5638c41a787b70f550a5e3cb82698d36052471081df0232097e08390f0829705247108085000e38d408c869b1c721404879413f917238b2026c3dd25c1001e0038e29009a175a003c04d1b1a001c1a68031227a254a026c13f09020524019801d009a01fc06690830a76282c2c1413f9c7204fc0a48e21004a00ac12f814b03a207747128e31243e33b4716414b8292097c6c6828b1c420464083814b237638dc1b68cd284bf00cc09f825f1c7a15a471d8485090e05247108119020e00ac66184b31c4a38fc71981d1052e44a472087bb0f7e212c4388e2d097e22f212fc28b006604fc242848702923884034811903be140c0a58d8d198638946809072829700cc09f8485090e05247108119020e44a4878907f00064e7a09fc1491c42046408384fd0a2e) (q (ReplayFast.packedGroup 6 0x466a6f2c62304963792714d24d0e51389e38692249c4b410c824934c9c4716345424e218e762682012c02500fd3876123944a9c3701542354e198a6e160a354c5d10df21a8a2c7c1890b1e01bc07f85e71c2e1aa40488e190df61bb437981750bce4f7c0f3806f01fe0384183815d06ea518c1e94e19831201bc07f858f0d52179c70b809102321a8a354c5e71c2e079c2ea86f90d520c2c08c85a5042a0e2270bc0d309ae174c2ea92170df21aa22c7c5e701fe01bc047858f09ae174c2ea92171c0b1be43504df38216385a6f7c08705ca44626cbcd970052393a6f6c2a5274937ae6f58c690d5e2ada6f5c6ad0d562a526f4c24b24c21a249e64de78a2a4a226f2c6890c9926d60c489b4917322e41f14ddf85220e3a6edcd731cc65502402c3b3100a35ca6eac52f0b323752296c7130a5937562ac8d5d1baa3c9a6ebc4511a41375620b94e29ba3287c5d44dcfa5fa00dc31e92729b9b1c44346872a9b770ed46d549b5936a0f8a6d8c51509b524ee3aa874f103222fc1f1893b25a510be04c893f085e27226d5c3e322aa451a6cbcd972125369e148955a9b470a7c3524da18df64c7a6cbcee304a6196a6c6c029285135ee6bd87cc9b131c9c1c14d7d80ea12f44c349e981a24bf44f44d7ba22a47e24f4c725220e27a249dc1f9127535e6952868a82a71c440a94d7387660e326b8c6fb067a50a265dccbb1e0d20461d9833310224b8a179c2f305de3dd253fc23d25f5298638a8114826b298453f412d825a04d401b4d11839e3442669c6ab19a512fe39084be945b073c5164679808219e2119c0f5046535b60e8919286bf03d41af496f8e1a25ba68ac6932ab10a161428de484ff09fc91345ad89be345222bc5ad08ad33263b68cc889931dac264436d86fe0db22c7c06f0b1d07de28081f6854f18e41534d6381ca54626afc32122e135762cc954e9ab701cca044d578b2a3f4210dc5eb043506a60f581a88b771cfc2dd4d4f80de491a374c7050dd12f862898be09a8b0ea47284d438a36448269fc70526d134d635692aa9a671ab49954d2f8be24d82696c3ab286534ae2f591c691f7179c47d4d278bce4dd210dc76d04350fee1fd8f4a9a3f1a8435385192559346e02e90c89a23039c0fe40c785ae031a687c2b3222d342ea4784849a131da49244d05860e09d2681d3210e5d3406400835299ef1c644b44cf58ed60c943694cf38642461ca194ced8e364cb494e92f3061249da675c07d01460412672c3ad0ed6552a670c3af141d1a6e1d6869a88af04d422b855c99bb48dc1cd4a19875e286266cc76d0bda187a66bc121289d334e2ef912c999b1c0497f4cc98bda5592661c58d283532fe107924e889b062422643eb8e1a0faa65dd15529b130863b485eb0c352ef62c692f885b70eac3b582da9453118c234805b20d9282e3908584917707540e988ba8fbf1f7c26b823501c127963818705185926de384871d1ea61bfa4d4c62f23da005a340c6810da525e6043912e92a7017cab448bd8a0a469245cd0bf06a522ce1e183391f49223638988598e02453a42bc3bf14dd213629b8f2e9077011c21e9507013520c6356824d10ea1fcc42d864a902b188436b92670d45204e10086f929b920464d488bf100e462c257480fa49a3c1a3ecc14706f11ede84e876b01751ec61fe86a68f4322cc1c1479f8a360c2c0fa879f0f4202343d883ad03961edc3ec874b2582203c0b9861e901f146c185879f03ea1e843d883ad0f6e0234960913503420dec1ed47d98f3e363c3d847b7861607d43cf87a10f621edc89a81a107b6363c03986f106f6435a3dbc7b70f3e1ec43dfc76d21311ee604c935b07aa27223dbc59f13e11ec618581f50f3e1e841eb81a11f660ea43b486050ead1ea6280880e8f43071ca9992d08f3f179c2f68fb28f371bec19e833b28511e5e196948c8eb3114432d47378d0a1c4482c443f887e3d640a891fa8d832bcc21c8af48d370dec8a4467faa0a195a143c2cb050d163e07f91a08173163c42b885910521f3423980bf017207f233dc3b3077e2fa233cc4a50c934fe4895827c8c073e843ec91b88baf042c3d44567838e015c0e244fd80ba454a27ac8210dba1922264c3ab2a9512fe2d187a088ff1abc3558aa488f3145494544758c060fb2182c035055a0c14708431f84960c7c1a5444f8cfe530a211c2a5074e0b7a202c8750fe649ac32543f58ed2413a1f5c76914510f463839064874b2c7452291b1163d0e1eaa394c30b0e4a621b6c5b30e3e1cda1b5c6bb26610d9e35f920486c710e46d7436188ba379a1adc6dd20a90d3e1d781c4863f495c32643178122144c9074301874a100a17cc33907e90b9e86986a285b70c842004297858246641a2428b889e54fa144c6b327490a0e9ed8b1084ef41dc9ed42698716226414c915f0321098e1db940484bf0a943534231806e18f4155820189a61a9a0f0c4490eb5052ea058c7c82831cf4382942c827f140c0f0883482330c2c90d40ef9b1e0c9a063c0fd00b202c42f98d8f22ad02ee1d68404816703d4738403f845248cc12b94351f6d003602d8c1c801713346c94007800e02ec06680cb018a223471c884d1c6a03bc6c685051c8219e40594007800e04fc7148cc901de36348738ce4800f03bc6c68cd3001a38b40058e3101de36348728e27007e02ec0038e211c72) (ReplayFast.packedGroup 6 0x1eaa217c07500e618d446d4359813210bc1ac92bf138516ce39e90b48a5b0cac29645a1816a01e2217c0d500ea01bc1c185b309790d666c480d581aa168c038806f030a083c06c40d78cce199496e40d581aa01c4037842f0309035647881f901aa4d6c04c8775127e035c2c5835881af242482188a7103a4b3c1f2823d061a035a217c59f01b10d661ac85f5085d035695b80d481af01cc037893081ab168406b80d507b21dd403a8073013224fc4e483b70ec62214399871b1fda26fa478c073135a50ea457c7690da117a62f492a2910b01cc03895568fab4b6437c8f2e8eeb261c2d1806f1af91dbe2f489508e730844a4d46738dfa08cc338c2ab074118ce02f942a8a430a947d3839f0df60ce40fa91671d5d125e24b8cad0d2a312a24bc68f0d12311a23dcd3f068e1b84373897286e71acc49a42f98c6608a432b41e3876625a44818dcc80a3014403f4195aaee22120afc3af05b104ee0469304807f14447a9402580de014c114815f007e01fc01280c5019648b409d8673032a105c7b9413b80a600fc03f80cb245a1aec029803f00fe032c916822902760092007cdb9001e078a088c1110b960be2184c5c90a26109217cc2f92266412a183c3a70735027627f84e10a3e457404e409f924e3dca01fc03f04520654114809e846714fc11942ef897e14e499d4287841e17b41a742338a7a00da0cac05304b618b4a8041638b0214dc305403f845200fc04fcdbd21a61b3a01fc053045201bc01f8023013e12cc09d8e4b1c9e19c40af8958827708a424b825a813f12cc09d84b7045201bc04f413b807e008c259822900a601bc09d826f203e0c2411991d28277096c0a38e4e813f4114505403f807e027c76e81632011027e0298229013e096a060c0431be5027e143830924ee08a4869867100a6057c037809f011e25fa04fc229050e434c32e813b032a121c259809f007e030428082ef01160c1c73f8edb1d9a3b1c72287d501ee010c159912710550c1e184814f24ed0bbe143830924ee08a4029815f00de393c869867112b10a1e029815f045201bc1438e4704e2034412d865312fd0a1e114901f0966014c12d82338ca6371a0cac22900a6065414394fb04650a1e11480531c8e48dc11941958832014c0378229183a02440af830924ee4bf40ca84511c9504ee9198287298504760a78ede81833b5c0b18ffa816f1414292403f813e12cc2438229007e02dca7d90e504de439c80f830901823cb40ba8ffa8183197403480c10a0204ec23b882d05de3a4474b811d1d390bbea0e8f2902ea3fca060cea7202e40e4a0e850d197102de04f84b3090e014c0af822900de0d3405b8ea72052089412d87bb08a220cca019033012230746b880c0816f08a402980b7246e434c119d3a504b5047607b88f0816f121c32e80b7023a04ee3dd88330edd04767238671069a027c029815f045201bc884825b044a047474140b79c8e19c4136865d069a00fc04f84b3090e014c0af822900de3cb475080ff02ea096c223845102760474781823303ae44243dd884b1066409427f80b68467024428a84db1ae238ca05bc10900de409405b902f0a3608cc0f48e49060e03ac73742339b8a55cc737411d888e0234727811d298904ee22387230272023c34e8d711c9e53148128373023a13fc90b8f031dc240bc05bc5bd07f500fe04f84b70966121c0e882ef08f60d3401f92370cba02dc6e088ae816f3a8428080b6807f12dc0fc8139013e08a40298233245a04ec01f825b0302443472095228277121c25984b705de11ec119922d0cba0d3407a81d103f204e404f805300de06048868e4d021222bc3dd883302760c1e3b78fc3201e409427f87388467121c25984b705de11ec1a680f503a2027c029806f05c60c2418382fb1cb6393409d8233021240d48168fcf2032141c39c447b81ea0744034822929f6439413790e7203e0b8c184865d1cb608cc8168fcf203240ec280808708f63342119c0f503a201a41198fc3201e40c404383df0a0a43ac0ff42ef83a2027c25982291d4e40a408482ef29f643941378fcd1fd20b8c184808701e643c4286903885df121c2599029013e3a9c7b087bb1066500c819805300de04ee1148c1d067a057c12d8451018338c40ca93a4813f027c0b79008813f027c0838e591cda0744731834d1b8204ea04fc06f0452528c7368e63069a3964259848700a63944068922d0cba027c81490330a0e02da04fc09f010202340b78e6d1cc60d3472c84b7096603d43ba8ffa813f0344916865d019e022c047808d1cda398c1a68e590966121c06080b72052027c1578fe4816f11dc417907f0a41027e05b8fc31cde409478182ef09c2403c8f4809e8eeb074428082330eea043c7854e5b9cb63f7a736c15702de3b42731c4b3045201bc80f8157208a12fa72dcfe904663faa72cc16902de3c92728ce4f04b5391e7238e4a9c9b3a747548ea71d423a5c17482329c97014c8e94e47892e12cc7db4e418452014c0378efb074e4fdc1cd825b006618c419c8d8d0049185630f81e90c2938fe12f85151d5d38f602c825a842f085c0824e3b8e761cfc5ee4e3984460bb414c4e378c7a0a8c3514e35874e0a9416e4e3380e600dc138826f0a7e3aaa0cac51521a64a2429f81949c6353ec91b8723253138be29f811e9c5b023c95c4e2b810a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83c65f837f0bea05cca1f8f3b1b810a1e57e83330e0608c445689a1216244946e081211ae60624143460d8b2618323c1c5ff1c310dfe3b485eb0c3d035e1bf926901ae1e0c5298b5b01ae2e8a529cc4914662bfc12592ce81af0dfc1d685ed1f8a0dfc3c18a5301ae08542f6876b16b22ce25aec721070d2ce659c90ee81af08545d280d7076251ac531869327aa2b4206bcb5d0d26035a5aed311167317d494f4a538e262ea462482150bda1dac5ac869315fe092c714478396ca2d847218b388c831364350437fa1761e0c33d83d30c820dfc5298b5b987a345457c4a5386fe0f4c33d87830c821da42f6820f14a62d662c5861e94a71da487785f522810dfe1e9867b0f0619045d28ba117462e443b485ed14a61aac3568b9f14c60dfc0578fb9041e2d6c0e54a538bda1da4529858b290d294e389823126b24c449e181f90bea177c6108b9e8c832ea46248c330c82310a4edc3af111b02bc2f981c68c831da42f68aff041e190435586ad18522d745454641841e17b4118864129de30ea320c7130a56176c44688cb0c82276a3c1c67b07a62d945b08b3921762d7c3b485ed1582083c3c186ab0d5a2d645298b5d9bc23cec5adc61f02e6359a3c1c76929de1e0a50fc5f518411e0e1968b5b0e1e1c041188b5d143e14ac66687831195392e6d392129c9353eca474e478eda085405d4e458eda4472721cd151581390610781c499b3177c6664b49842a336206bc58b29fa2ea406b861088c317cc2304a1f96b6176c5ae46c78d8a1b1c070467b943e2d2450f867b17213746362928d0a22364a50fcdd10766287c5b24e3385ba41d471e4e31848e44e239bc32b0e6d251e38689469c5b1a346224361823e0d8401b4e17848a091c57d4df385ca3dd26f1cba71b8222826e9c42b1e39373e0908dc59e764e1450c4dc19b822bf22c4c3af232907c60f885889b830934544467383da4fd22d4c5f10b52521a00cc0190ce536e600c8e2c8277006409d4233803208ca04fc019013d0bbe00c82ee9b2f00646e74d1b8032346a096c0190259363600c8d969b13006470b49e9803227a268fc0191a3d35f600c8d8c8fbf00643ef468180321a023d8c0190f611e6e00c879a862f006418b4637803218da21fc019087d1ede00c87b686cf00641b3400d803200326b8c0192945046600c81189a8b0064a704d3f80325312697c0191dc5248e00c892299a3006499249ed803227b2664c019297d32e600c93f6996b0064a6b4c1d8032400a5f4c0191a8927c600c8e42934b00644d2448d803212324e5c0191839272600c951e878b00641e249c38032399a4dfc01925f926ee00c92c0936300649f749a380324fca4c3c0191a5d25fe00c8e4e92e700648d04969803248624afc019243d254600c8ed2927f0064724490980323b2a481c019242d23c600c909c918b006483840e18032038201bc019006d221600c90408f730ff475747ab8d5a268a3bdc3e105220c347a046d9a4761b649e146e199a64bd22afc24b0c460cac3bd932888c30ebc057854d039213049ee445f8bea3b0220ac3ad0be63ae21c9c2152a6508c639d873d136230ec0d080190e7626c4118873d1876272c1c9855f0bc618bc29884610baa13649f7841500321cec39e8c3b1362272c11883930abe178c29885d509b218bc23082ab0f5635121c9c0190c5e134c35382ab07264c0411943938032134c31786a70556537405090950726117c22592cc8abf1cec39e8c3b0bce1cec39e8c3b0a6e1cec4d8873d1876068439d82310c5e1cf461d89ef0ba914861d3852084631cec39e8c3b139626c42af85310dc24254224845d04611b8639d89b10e7a30ec0d0873b13621cf461d855f0bc614c462485d5277a162c3dc8aff0dc20e7c9d783a716ca2a2c9c692bf189d1b8639d89b10e7a30ec2af85e30e1a49d45f4853118921b843a086dd05220a94545824d27761faca2447b98b161cec39e8c3b0abe178c79c89b10e1a49d462487430e821eac3dc8fa715162bfc7408597189d1ee637d833925c21a8a3d5cf3903ea178c29885d50e1a49d415483950d3e49c41ec455f8e761cf461d85370e761cf461d855f09a638244d840a1803253740d38f2f09a60e643d886a5242e02848134775854a4f0412f455f88c61cec6198c49185210e465a89b1290a310a230c46124f6157a399c3a92056382238dca29212919ae28d91e48ccf30c4a378c46885f006411994ad006d08c600c846729ba069c118440d8dfe0ff600c83fc85130a44144437f87520ebc5314379803202bc50c831b064617cc79d81c90276133470143598d5616ca06cc76b1c4d035e2fa8cc88033006406c876d0b3e27c41d685ed0ead03562f08fb88133178c74d407580ee3782039c3a91bc501c6280847280df16d426d4065876653d481e4027847a3a9200cc01900ea01bc85e401981aa0d641bf935b1212006404c824b137608f43ba807300e201bc142865725e61bec37989bf06f21a3438893ce803303541ac890906fe4d6c04c834d0032009c21789bf0d1a3734388889d114621d43f9887f068a425c3728329065e0cc44af89c900ca3a9412a840d0cd2035c335440d8d6637b206bc099137e01cc3338fdd0f71019604c868d1212231403a807300e201bc0328019004e26ec12d8de51ed2374c79e8ebd0082103406b87710f66) (ReplayFast.packedGroup 6 0xda482d357120a1742796c03709b21ec2320cee3011e0ff432080369e530c2c18186a29e4b1b5c77a4f1f9ae63c7481e4e39839e043c0c8915f1c7134062ef8bb893f31aac3a443c19a0227e41e04a918d561ab45484e618be6134c73087de9e3b0a440c488129e3731ac3578ab89e2b1cec39e8c9e98b711fc62d4f118d561ab45394f0f8bea3c3635987d49907177c9d143d987360f641cd81ed07412e4e5178ef3169700d46414b3b96760efc1db8b9296772cec1da8b4a9e1706842f3853d09b21752781c0df26bd37de31d8305860a3baa680cbd318260ecc5c14c838c763bc2634c7170eba34044604c55987a37dc6514b3d967a1aac3568a8c8f571eac61286af150d314e62a8c6919052cf654d86af18a5286e50d934b076a0edc59e4c69886610dc6344c55886a10dc62a4efb99020d9c7714ef58e0641e2779c485251e28bc06f82389de3529c35041f18dee1bf40fa81f09ddf320404f4eeb89a21a9a772c73f17b1392635d8e49298519967728dd88cc3198433186651ff919867c486611f293b967c484951f193b8e35186a501220ff2770c05f08d13b7e07390f6800f00f401d80068937126c7009009092a3fea76ec0df22451e0e392859f029e1e0a76dc5e725bd2ea63b48ba8921324242b34ed797de10e45fc4ed38e7e208227ac72b113a227c43a84f48d17163437044618d1613c409084609d9b49f46ec4ecb8b3e3af2764c54518f13b1e0e18951234e0382761c07b00c53b0663c85db1919252691f89489d7b083c1bf4ebb8bbe2a4275bc0f100f1054e13281529d6b0ea480a4eb384964dea755d353002d3aa62cd900a825f04dc0978d2e9d4f4b544e58e029d1f092c1238a3c9cdf39bc5954e518d5e177c2198e8e9c5b03d49f2467d8e4219f206bc72701ad0de61d783788e730eac39c44979c5a125a05bc0f7016d078e38881e29a1f0394687435b8daa0d6a2fec5030bf9056611481588f5303d4728477581da1ea2318c3a70ee9112e318844a83c314cc0f044f58e0613d2674c4ff19d132d68008cb49a8b022c6a247df8a6e1f7a1adc74106b533f60798cfc8167075405945fd83aa17f20acc01f02b1394628094f891971cfc4654e239c462ac265cd3f11971388e7118a98919f10dc21a8baa8c6f233c31b4b7596ea2db2230c42b08c12c560648e50852b0a54a0f942096132c242ef8b149d471d3c16c465b88aa196a0cbc1ed22cd05160cb814528d13a8684b937b168506960d28ea10ba61bf44d74ea1834a1752639d3a718a6177463947599776177c5d846818eb24c04a0991ec8bd31da42f486810edd396e72d8c609d3b2c442ef8b049d3731ac2ef8c849d2f2d9c2ef8b6c9d27032c06480cd04220f6c3db46c38d864b6a14ac721052905861d781609bfb14bca20449ba96237f424d8ff89d231c3c3ae4e8f8dbe1b62746c7f10ffa424236fc6df0a9118de29b8636834708cc0d18df09d13203c52d44018fe64f6a104c76b0802100c10488f09d0f05b40b984029d072a642ed8aa29ceb48dc73a4e81814e13da02ec05900ba072a73fc9a5039525162f889449cf325fc7db4b63828e04ac5b147bf8bda1efa73bc2330b9d1f6637987d89ceb09c417d82d89ce31c2c31789589cdf2b641da8aea85cf48dc1734e6792fe34bc84945619cde15847338dd700461e6c392870b004618bc69089591afa1bfc22c951723023d4c28a86a29cdf3a942b04d538b46354a225c44b212539b639380169ccf1c9c00b8560901f3c1c453881d113a201c1da880f296a45a22d4c7690b51398e0908b90943f07e450f4b91972201ca222c4451385337619c8cdc860f0a941d8830699bb3374a0b45619cc615844b38e2c9cc7158472cc6931cb132be3498cae84330864a3d4e5b8bbe31e2657c68d195d39663468ca09ca308141d685e70336393e2b380b12a6508d629b82349c9b08142014e2d8d261a5c716423984721a920c2c18100a20612721c3ad252533ce1d58cf28abb14bc2ca855c8bd31da42f44e3d8e1a14c437f4e2f8d263262675c9a501c225446754dc7879a0f3c0704dc18e961b4a2b0cdc10ab31aec2408dc688bb17bc096c45d0ab61564224812c88bb17bc2998885025a11742b04e298d562f3270cc2d91c7a0b726e3c6351b8d19f637c85730cf9378e2ed8bc29b9701dc87a4a299452050a6e0cd790d2e1a4c61e4d798d764d12621c76900462ea6684868106fd2e469c992ae86030f0c1804b65a12e44dc8b445af8b5e2d2246dc26b11b52d8e0cf8e2e96bf04bc01b4b5b8e7643725acc3cb01c12ce61d3935c95ef4d34861947c94a7286470192d500c2372a45ecaf50bb62bda23ad3db150d11363fe940e850f035c62082870ed6035c623844d0b5222f2226cc4f174e2bf45b183bf08ea11346f14475842a51ac6f086ef08ea0f6c1859302917b035c6188ba7050e2bf410a8c39117a35e43fa858b06fe199a45ec0d7189e311c5d3828715fa08542f683ad16c60efc09081c50312378ca3595091cca458c6af47f58bb614aca2c913e850f035c62080d7189e311c5b18ba7077e0f4c3fa87690b520a1a3fac6ab0d5a309c5448a531ace3782143c0d718622bf46278be7174e0f4c5b18333077e311c4e089c5050e177c6138a531ace3fc46f08a891b82378c7bf89350fea073c18888bc94a72bf43b48be716c6)) (q (ReplayFast.packedGroup 6 0x6546a58d291a8e3cfc7d041678be618fc1628ead02ce0624397889d100e20c47428a6a858b095c0ca8d4882cf1cbc44e8f2f0dd6059c931884f0fd218fc06b8eeb0d5a0b123dbc76b20ba32041b383190f6d3a1e7b8876b20ba320474985f31d0e35141ed820503da54ca743cf710ed6417c797905d19023a4c2f983ad1dfe02ec74388f1840a0d9c18c88f09d0f1bac7b885f3075a183ca9981a91d0e160a7cbc2150be602bca9985cb20d93ca60fa8f2907b53dee7658f70949f18fca28954921de293a7bcc0352631335e89f8cd713252fa67f0950b001900660d085e71e46159c00c4acf959e2fa236ec7270dba28ca7b8d50f1ee13dde15294909ee318fc7a84f59aaaa299a7a8c25707490be635682f89e8704644b986a294bf1dac1d58a5e9cff10ac3264da38e061ab4126905091e73c7c96c880d0d6639fa056c3a7054a1d942118b55011602b44d88cb91e0623ca265c4d30bca169429b84cb23c63cbc0f784f7014e248c1b38da29e4b4d3478792e2859b1da435d94c30da201dc16683f495ef0a941ec4ac1914e207444d9047113a213c7928f431d862bfc5608af715c53d0e453881d1136411c58c8ae715ee2b12792c8a7103a226c8238b23158e2bdc5744a51910a2942775ca431d862912772c875106246c45774acf855632e2318c70f0e2618c45674df18bd6276484386f10dda3b9252fc5e509a642bc37786ed0b9e37c496c81ef1d020d9a318d55514bd0286269825f0c621be40504ee5854a3a6471f915b0789293e68a8a4e9d8b4b6479786b329553b0e21b8f588c57226c4539047103a18ac3ae4e7f91864d32724c73b1dc9388e19c8e228c43156472c460d8c1a18849394e239d324e3c3b24dd387623626186877c9ab316d42c346d78522503236ac291215113d638084f50dae1b549084d4581b60c0c79a4d0598c21abc5564099978602645dc4ce98a2e3eb2673c6ad0d5629025c6c14d1ab1068e00e81a28bc31da42f04b558c763baa1b0c5db28c907860f0836092770ed449d4b09a7da39fa54ec0f519cd28fe2078ce88347033c0d1455f8e0e157a217cf73085d04460f7811092af03346c440c792ae031a479c0fd1a8922161258356874b543c1d2487b8b16374a3cbc5df0f2d216612f8e3f09b51e5e35593b08b5f1aec981430186f60c02219c32122f10f0e1d583211c890e9675284330b5e0e9478d9312874b16bc1d28b2a86b70d6c7928858874b16bc1d28ea5086616a42b0887b0786555454b43c390f615841e1955515650f0e78d887b28a215843b695550ac22a8421c8797078629c243dc56116322934586843924da2cac43d88531692177c21c8b550dc116be93483a508663a942d7856127aa345444286ab0ed60f0c53245af8b5e23cc2b09147113a3a7439d91d091e716bc2b0876d228e227443a91b10e7647444948b088b5f15848a3889d10ea290452186ab11e616bc51f44339d4a0e942198ab9166209141bd8d3b0f7e3292219c3a51d4a10cc9348561228e22743f98ea5153a333463993730eb252e458385df16252a762b09147113a1fcc357876b160e52e47a883c387861a6a219d269086616bc556443395262a6c2b08463150e10cc1bd8ff6874b0e9452dc6351c9128fe21c81950ca123e621c865091e710e45de8651049628fa442d313199a290c2ef8a40874b49a41d2440594b6554453643a59d4a353472c8d4d171a3a941d28ec320a63dc40ca86511d8a2c9c6549147113a4f54202854715391b76393940127aa388a05dc20d01750e967528d4d11f23d0c1d2888511e50e965c68729113a21d4721914d0e7a1b741d291d9193123ce3b583ad041a102405d8d05041a0e8c0bd88f29e873a946a68e4311f2333279fd46720e522162f385a51109390e72d94751d3923ce80588f31e7e2fdc7214b159a0a3f5247ccea51a9a2e34394889d0fe623e43568f530d563dda47cc729113a1fcc0ca88f91e852216192876b162a236447883670dda221239bc24b0e6d3dde7598a409ab318249014b498b162d226a6c59f169109ee6a68d5904f6335210bc07d042d3dce04680910ba53dc65be872b113a1fcc59293db15593b0e395889d032a2a443f98b7d11f34dec59248d9875a4a9a2f0c5e12481235647c88d5076a236236fc5df0b1a10cc36f4e77939639da729c0a91ca5051e05481311d85047e1d48339033a04ac0a3904d023d0276075809c9edb18bc3538de727491b7e38086df113a1ca436a91f48dbf213c36f4f6b875a0dec10684089c9f17c400e81371cf522ce10a85ed075a393a30fc37b1165186e30d85630c3d15d62ba955c9ed30eb4a504e4586f639127b3c20d06f64f4a4e1c70b1391221626b86a082c326c42f889c3110a00dc2aa81609ecb0aac2464f5d876251aa668c72119a13d6e12283568dbf1b7c4394f598b1a13c27a9c6ab0d5a29527a8cbb10d5e29b21fdc1df07f53d3e3a789289e9b4e947b182ad01be4a227a4ca2f251e1a920bfccff02fd3d1e26680e09e8b0b0ca3094049e872df45b686e116cd3bd6389833322ed2f1e1328bc685f3091c77a427385f209ca79fc16f11e50b4626982d0997b31f421c8c6498a70c2c482466798a6199a32ac7030ca932c665e8cb09e7b1cf439f8b969def1a8c352863b09b518863108ef69e6b0d9c3514f1b82fa3c6a182c3fd060a) (q (ReplayFast.packedGroup 6 0x12f625b899e85ab02440c386cf0d32195c84980612682270a08dc1870d9e1a6432b90930e16173408d86f724e20b521f6ce1f15c50b560c386d30ec6005c0c386cf0a2a1c2c34c86572126173408d80910d9e1b4c3b190930d7e54341c189a505aa07ac2d1857d06ce01f425e42d58fbe4bbc0d88d06830f1c2c0c3876b11b1061e4d18ea505aa171c2e685e91c2a4d04048870b262e06841f69201136e4ffc3178d212a4e52cc3518061214e33fc364822f0366061a76dca6f0d5e2eca4dbc25304a200da0c3c62f01221c2c2d18186800f001c03c4187830e27243d049a385aa17342f48e151e463a9416a85cd0e16268c789869921263c84772811a93473a9490082d50b8e1c2c11793a485ab18bc32b89a30e9e1d5416a8ed490af215c52e49a393461b2476d49a3a68218bc69086a300c2268c90042d58b8a3a94365917f25be1a64304909300c20b5428980910e1633fc5118255136e15dca5784bd002d17a63b486cb0d32145484992890bd217844f745e9812217a47494ee58e3a005a08dc6ff20ea046c6b84e93a57e005a747c06d0112141c88c4d059d1e2bb41228a7a90f713d443d914c970f15841ad4b71aa26095a4aaca911a091b1e94786ca872713f412c421b84360e4c10a83ad0be602bc0e3929f03de37c4921439384363e5c749421b8eda0eb47438b87171e497c5b8821b0bb63b945bc421b875a17cc77f8a5d0e061ab439d888710f246c45c5889710ce1fb4123870d0de21bb45b88eeb1dca2de42f9821b1b261a8c26082911cfa0b1c5c0818901260e4a10dc9550d8a086c84d83c51411086e7728b7912aa06240cc81410d8e086c5c04eeb959a232c5a34ee58f6a2e0236bc6e50dae2052214c451002d0696055825a82cf0ea42f384d302ce4b5c0d286f908513b760d092a70de2422a75dc70527293aa61268fa89d2708546104e878e16413a2abc7070aad15de2bb857320e903a60748dee9b6b13fc26f90848a17443c414850b1b6a231a6fccc6b16d20edc5f84a0b86263d124f4c06700da37e23e9c0e523821f4a487c90f069511662b083d485db12040a78a0a85430a849f4415188b2111c0a8897e8447088c17689788eb748dca72839a82a305443ad89e904e11d6e392875a9d0b30c42ef8c26843717d410d4d57867a4c72097cf21025e355a735c45108aa3a726cbc3bd1b2d399631792d89a3f144468f4e4f8e761cf464c4e4d84520b9a708d0930cae018404f442f875e16a410780af085d382626087b09b930d9c3654d558e46530c82b8dc89a971cec39f8a708eb70cf47d741378be204dc319875a9993176c64d43cb875a0f2c7264c1d886e2c02560cee9091907361d6820d0399294619c8e98949f3aec54c41539e6a0d9c0a9494f8e4e500425f8b268473133411c48f1899a371a3bfc6ad27ad1ca69fd8bf88dbb1b1c3514631829e4f4c02881808c2b14e401b44f98152393a268c6f1293d00be00d802f08d213e224dc5df17f1113e37e809e888b1114664401d803a067c0959418820b03642f98105075e02bc2278e3500ee0c6c1178af70df63aba227c0d9020a18fc393861514620c8c70184d1099a4b541c1863101ae260c24d84852106113a318c105075e18fc30a80770be608bc71b8e03099a02444a880af08a640fc7534615815e0ebc50c84498156461a082c6930c7e11240f6863f0e4e036430a84490706035c08283d30c62095c3b485a9041e32fc1bf85f50b161ca444e8ac110621dfc5278f548c2b0364224863113b21da42f98d790dba162c4a786150e5607e4109889d114e0d9c40e86d1061a0f947728a5114791b7622480d90e4e0e0c75444498c7e095c39380d9070606547af41059bee134c813954724fa04120f6c769197e083c2d4896713b217cc1d49485060a073421786f10dda07b405286dc877b112426883bc8f6f11a477094528e371fcc4038cd68dbb26bc1b340ab8be602ac986466b8c6a1b1c9cc44538be602ac229460f81ce4722221c29f1e8110be2f9906d09f635542688ee0885341b435086a7014a36e2201c19d07410f6e269871a828b0ea40b386f902890f1e9cd8b10863b179c98b842e86331344221863b0851036634980d8860b067409581c4820b3bcc24d40d9875a3dc406c8104858b17cc77f4105841a3dc408280af0be654cc190946b1cca3d0211dc76b20b907b670886a3055600da0e6c13128a5059e2698e0882a71a841548f46828b17cc26992d925ae06840d2866a820b3dc40a280bb841a1dac82e8c81075a02ec1e38153019a02941928105137605bc3074153878e32041e28367063102ee2f983ad1dfe1bc43b580bb14120c940cc87b6828b3dc43b5905d19023a4c0a28f2901760c740a98317183a1a820a9cf711ef61dac82e81451e5202ec5188c811d2618fc12b85f3075a3bfc37586f120be100c3db81ef03e607142b381c71d5a048409580930b0a0c14237823b12520a440a98d331566451c867889d2a924ba20a9cac902a62c9a0a2cf710c7e3dec12b85f3075a3bfc0a281951a7505160a28f710ed641746408e931a8a0f6c0f683ad0be63b747358eff0dd6417c7568582828b3dc43b5905d19023a4c05d88f11ee21dac82e8e871ef602ec518830d0156024c6408e930c7e095c2f983ad1dfe1bc482f84030f6e07340a2830504760a440b386dd090e) (ReplayFast.packedGroup 6 0x15142a1913f1b2a14dc0a7894e85db1cbc9b5858b146632a429b82ec911b0ebc8a38dbb076a227445381f9100e2074446899307c1133e192844d181a328c2678971179a23cc5924993861a06246ef8f4092e30c9476083af034201cc4468ca5076207e46d548f3864a0ebc2ec84c519491fe6196872f1bf64ccc3fc88a6899f0c946068ec116fa05145e688f3164911362268fb1064a328c2268c11099e3ec41d785d9165225c45e884c5195525c67d8814b075e06848098073111a04841d881f907c62064399c7f304960d2a267c44d02963ec46088023075e2e044b881a12026223409081f9165249543f9881907c60f941d8830d141a1ccc50c86fd0de21bdc1a084cf1a3525c62268b811f6230444a6cbd1165223ce1d9845a89ef08cc4b88036889b17642268729093602bc26984f6889b15842268c71064a0414760444d8ac223cc74b86931cb63a9490e8e9d047a1dbc9bd930907661fc4140844c91e715841928105028a2df46528f25179a22fc4038f1e91670f9c5588e83149e05145358a7915660ed445985f511e62964786845891e73cbc37c88f291670f9c558870f1d06293c0a28a6b14f20ed485c88bf100e224478f8a5891231584308449b89362fba3b7cd01175d0f9e38485d90ec60f9c670876e9027378c5dc476fa54e3a0a1f3c3af0ede2ab41f38a470e8e37a47a78aae8edf0ebc52795251d051d76186889087cf0ea41d78a6a87771c5c1df875d117e201c1c58f1d11310ee61a5881d280a45ac0e983e6868f3a0c7608729078e2dd49d69396864b17cc1d78a0f1d550c060578d2c83db17cc38592ec8397148496541b993523db469041679f662f84352412d825a329a055d163045e02ac3dc412d966617b41808bdb0752072c60d8a2b02ce0ec41928c9b19660edc5c58339073606e42ee85db18da321c1558593025906e63b48cb302ce0c9464d873d0e0e17b40f687490ff60ee4373852b068e06e464343b98e7a072c60d8707115a217c1808bdb07520ec41db8b8b06720e740c4839b07760ee42df85c10bee1dbc96f8cac8edf1c1c0e58c1b0e921fec3f7829106022f6c5128617054a2aeca448da31a6a0d141a5831500861b94197833121fe103c32a41ed8bda0c045ed83a90eae1c2c65686ab03da31b2192c3b106022f6c0e58c1b00e62e2c1db8cb282cf1dbc64d88130bda0c045ed83a90396306c03a901502ce2aec6f58cad049a0c9438391ab0e9207e43fd92a9255d1dbe40981cb18361c1c39e81ed18da22cc65686ab23561d2441081f90ff621dc03a9489068a1b943278fa3086a1dbc62548b38bda0c0475a8bda83db17b41808bdb07521da496f81ec90270c045ed83a90ed2204c64d85dd0bb631b47138c869027059c4098c6c82cf0c040b38bda90270c045ed85dd28f2326a3fcc23d103a373a3bdc74d075e028c9f582ba8d371c1c39f8749101a232c11e83d12426152e186829102bd116e22d8121227e1fc43f9912510321dec909445b8be602bc1d78f3b039207e44da41118222071a180ccb305732ccc15c830d22f2329a15cc1cb18360ed41f0881d0e0e072c60d83b50e7e0f845b28819047a1fcc403913f2426264c090829103120c043a482b91576162463686ab0a950c06148823d06021624a448cad08b6204c6648c86860331b465385df0601152ea738cac898b0ed405784c510321fcc403913f2692264a262d4d922d207e4186888d1432062453f447b854a4b2a204c27921210f2e382847a80eb01d48bc4349852208f447f42399eee0f120e5d50f0395086e097801683972ccc65385ed0eda0eb455d8a2b06923da465682390fee1fb410d894d20ba024c0528d3503960a443398f3484733da4656823926fa2e2a1a4cabb04722e2c1a48cad276631b455d86af2176321c2ef870707963b4c5ed43cb994e2aec63686af0e0e51e42d98c9a86933da465343258e7632ca11cc76b0c3e2f6c599820d06f60eb4515869b079610241d883c9064226ec1928abb048a22840c48367047222cc6534301898a321a10dc2150eda17b41d68e87166632b410d80af1be254cc5ed818904963d74450421b8eda085469583ad0eda3a1c65694890242086c6fb8e27190e17b43ab8c4b1dc210dc12b8d4084372ccc1d6876d1d0e32b4a448e27190e187c0b38b8b19360cac29585db06921fe44298b490a95072e5998e47061a08543b685ed075a072c79d809315763a1c65686ad29120b243f590a126f6425c10d830117b527d639d93b893871c1c78447198e321c545c749a3807a1f8a369c5cb29991436021810b010a01b428682eb23961e7488587910322026c2da84dd09b5084610880e08d931b24a9c824b14951b26a9c8ab68d33143c17581d5062a43ea2f4d4b50ef9173638b83532112223a2bec23d074915de1df8cf6897b3de442c44558ac24f5216ac3b11b123862003c495000d061e6278be7076a2e9a08dc0912682046c26d8d211d4a037c06680dd0a2a3db46e486cf05961dac193411b830e1b3c34c86570d7639340c386d30ec61b3c34c90930236115400b411b82364d040c386cf0d3a483434c86572126018428a86bf0da61d34a86846505aa162c03080910e16539c4d2801d038e272c05889f50aee3b5216ac1872a1a1b3c9a086d30ec61a64849865700c20b542328383097a402c7c782811fa5)))) (q (q (ReplayFast.packedGroup 6 0xb947ba83b9108a20b4144428f83aa3e34281834701c60334147884510d6147c26e84e109ce3e2c7c3842125110a3e1a382638f12358a12ccf9504b23df40818f1700da0d1c7c6826320e62114420828f10d21adc2fe428f868e20b466542639e2e020c7c6834715390966041806d1f1a0d1c17580b7153a211478b878901fe098a059c1ed1f123e440598f8b01f237647c68f9104fe09647c3427f9b6a210c41b85ac84b33e2c20880fb1e2e075407e8f7d00da3e34281834701c609647ba8db31bdd096602d80fd01f224c4169951704b102ce7c68503068e038c29280fb1e2e01b47c68503068e2114420882d051e407405941ed9f220f9c0f68f8b04fe3954147c0fd051d09fe7c883e703da3e2c13f8dd902020a3e7be82eb05ca0a3c7ca427f83da3e2c05e8f8d0a060d1c071827f0f0a1e34434884b0a4d09fe1a38d6283db3e34281834708f6211442187890f2207b47be80fd0202098c72a41ed9f1a354417582e51f2a3dd424d8e5509c2011479b822b24123e1c030827f1bb203fc24281ed1e2d121606680c5082e12cc01b8485210619bc089449b81f2124e9138dd888f70d1c7c680e30a3e138472a80fd199e3df21f3cf8d1f22140c0618e5501f203ec1dc8dd91e2e3e341a380e307cd11362b88f8e87cf019c42288410f1202cc001807887730d1c7c680e30a49030e7c68f910a060d1c071808307723afc03481df01850ee606680cb018a0ee478b80ff1a2e08ee11d8dd8878f376401d80671efa020c7c68503068e038c06584e1013a147c15782b3108224c47ba8e2b027e47fc77683991f090ee67c881d501063e34281834701c60f1c061c835018621042da851f09ba13841dc43c783f20d1c0338dd900fa26cc2b8861c868f3e341a38f8f077712a47c94347890e3e3406680c51aa20bb47c984ad093e37647c3810101f203fc02a84170ad23df472a8f17090a15c42b28f9103aa3afc03483bb05d20bac1728f851f2a3dd433783f7072a34fc1a343bb9f1a140c04180e31b36030c26e84e10b6a0ee62c38f8a868f0ba48748f8485db3e347c484931f250b0e7c384a71f250ae628484c685270acc147c69d1ee90a26a01869d1f15098e6b18dd8847709fc7be41ed9c263a2a0a5c8411edd01ce039828f069a17640f683a9028a08ec7608105141e052a11dc07303da0ea4a1189a883db01cc14781ed055e098c11d84d305120b0c9508ca485130ae411dc263051e08ec0f68729272e204c76083b30e2e0c4c40b828927c5098e11d828f069a07b4157863f05da1ca49cb88130e2e0ccc131838b1ae6021c14990c1078e0d1c1268315287e451449a850f0b6e01a4061426384761ca414781ed100e206413142ed851e01cc11d81ed09a6551c15c82c3182632a478f880910ee46c2161c4d3077e0eec35987d50d4a17d4148888f22ca0e2a15cc28f00e608ec0f68b9917a6098c9588f24851f0a3c03981ed16ea05145a08b8305720ed4a6a8ac885730a3c11d8b50851f0a3c95f807303da0abc0a282c30ac232ac5e882ed19461a246aa82b8858701cc0f682af05da0b0c1dc42ed8d02005a161c073028a0f9c03981ed028a08ec1618bd118220bb4594824d11423c7447f42c380e607b40a291472aaa226c56c82c3208e0ed49698f0f1d210f9e11d81ed181a2f346518b25219e3b2440743b983da32ac652955516550bb611d8bd1076a3042147d39705da4e5c1dc814b04761ca403984dd03da0a3c1e342ed84761ca403982ed03d90ee611d872900e607b42b0814b05db1c243b1905b078e092440942c384762baa147c2450e8e0c4c176872b1b9a1b6c9f087f70fb61fb4146828f05860b2474f803b0fa50bb618982450e8e227445387e90fe60ee4164407383da01cc1228e9c80e73a740f6823b09360c4c638874705da3a5c039876f16ca30ba039c3a90672068403983a107620a4450542ed83da08ec24d831318e21d1c9ed93091efe1fdc3b783b10fda0ea40d0945b073d08ee11d83e703da1764a748e5b01b21584aaa8e9c84770bb42ec823a87cf176417683ad1d723ec411dc76b20be400411d876b0d623982176c1ed055e0bb412b83e7135231c21f3c41518e10bb663882ed082a052a176c4c51d4a3b020f6c3e70a86052c176844d08f607b42628ec08a870bb4226847b0bb2169452f44cf89a6380a23dc3e715620bb42ec8a4728ea53a4556444d85da293c2ec8ce11f6211ec2b08545113a1fcc226876f1d3a15f484b447b8bb20364a748e5a889b31c49b980d9243a396a176c3e7116611341768fb118e2133c2a18073185e0ec430885f508f5150e176876f07ce22cc22682ed0a8a150c44e45459f62451c61741c983920a449aa45438fe63ec474e9097047a3a9472144cf85da31c42da849b07ce3ec4459844d1d2e1c4c395889d1136201c3fe81cb0ede0ecc77a903d1ae6239471c90de8397068415281ca898b1d1c2a242ed87ce22cc26782ed020a30445c0894d028a052a176c3e711660bb4655814b028a2f4460883af0bb2131459442ed87ce22cc26780af0e8e150c176872909a63fbcaa3842b1b2a303a2a1c4cf089a150a2a2d313078d150e19c82a5075e1d1c2c483a1047a068479983c685db0f9c45984cf0e8e0bb49898ad885db0f9c459844d111a133c9cb8c7f05da22743f985430ff22caa2a1d3970e8e) (ReplayFast.packedGroup 6 0x3954004899f1b2222ac33082ff018d01460db8d771ca90106028805f1f0e05b40b88f171bb203b402080f900f21e34425809d1f1903e602881711bb2017c161409d813a41cc7c840519f1e017c7c380511bb212944dc8f8f026622c4519812101f242dc07d84c32802044e1958e8d24a903ee07c80030c62053c4d6945d03ce24646a283d681f3017c7c38f8f00a2376425280f9026622c462a8f671aa20a1c06c93a10ccd03e602f8d20817b06ac3c28ef91dd9017e05e8f8900be05c46ec816d02b63c5c75f87751f19017e05e8f891f1e017c6ec849901f213747c68501022603c478b81ff106603ea0ffc4dd017a3e24099940308e63e2c00489fd00f2349472a41138a0212643d48845105a1e24239800904f903e605e8f89093204cc85584191f1603e4a018e55105e06dc0d887cf1e2e3bb40e780ef9f423e3202fc05f000601fa05ec0bd01de04cc02f91db0c5e017c8ed841708ca3544089871d085103be099805f23b6105c2328d2f0be60c9420b80031aa2260c4cf80ef01be0bfc6854051800601420fdc1551e2d07b68fc813c83c34a5c09ec1ab1dd903fe8fc8ebe81f71e346b181b71ca903e624c84110a0e45846b140e382d23c5a061cf89280611dc7c584790cc102f60118f92808b03aca2f809a802b139c41d4003802a395407e8f7d00063e447c68503068e011467887d0808b000c7c880451e2e075407181fc802b000c7c880451e2e07547c68503068e038c00a851f00cf477c42340159f1a139c7c380151f1a033426e84e125123e2a022c0ff0206267a00ac5b5008a3c5c08180ff00ce39540018f9101f202f406183c71f1200547c540f981c63e341a380031f22140c2fd886d108e1492022cf8d00063e4428180e3008902ce273945f2411019e7c680031f22140c07180fb1e2e01160ea85fb10e21f440fe40039f1a000c7c380451bb24b0c3c2878b1052443c3e781f71f1215e475f813d23f23e14776941d03ba3a2c7fa804d83563c5a022c0031f0e038c07c80ff008a395478b8f890af23afc14787950f9e383a022c0031f0e03e472a80471f1a139c0fb882b0f220962001cf8d000602fc2808f890af201341b780671f0a105c0228347018a040407f805509660ffc4d8867a80cf033406580c5052637640338dd9068e358c72a80fd133d01367c680030a023e242bc8ebf0ad23e3c2828f951f260d1c07181ed1bb2082c09e8f170f76445442e87cd0b2207fc2b0804c80073e3400181e11f1e15a42b68ebf03f6376404e80b283f73e24022834701c60324065810101fe3df478b81d1001e0b947ba8237072a0ab4a878f0483c3000c0f081ed8b16011437b86fd018a01540f68585082e26c44df90e883db03e472a8055008a0d1c7c680c506ca15e47c481571d16010c6e18f8b083226c487441e1800601147c68dd904163c5c0f08ebf06ca15e47c48e5f0f9e3e840e78eed072e43a20f0cf8d027a1eec4258f6e827b082c78b81d1008a0d1c0718d6d027a47e41a680051dda463c1ee81fa8007033406580c500063c5c07f823a80073e140fc81e11bb204041ff81e11bb204047be83df05d2074c0018e55068e020c76f8991042e26120f0c1d3000639541a3803b029709f4033c78b0f9e3fd2001c3471f1a038c07c80fd01f637647be8f1707be074c04e8f8f03f6000c033409d8ad207b47c44045813a395407e804480cf019c67e814a813b027406280cd0196078478b8969008b3df4022849283c301146ec803b013a0d1c7c6827d0f0e1e2c3c887cf1a223bb41598f8703c213742708262856701146ec803b068e09f43c38791051f48247c6404581f239547c680451f0e139c07f8f17068e038c90487950f321f3c425851f017e3e82074c5791d7d01160228f89020202746a884170966538c2b983f70d9d011607c8e5501fe3c5c0228f8f013a3e340628d5101d23e1c02a828f09ba13847c58419061254b436985b51dda073c1598191020e043c206857b1d7d0ace3e3884b06bd0a3e7c6850101fe3c5c0228f8f068e1ea44228843105a1e447e3825981f239540f0c0e3013503a607f8f1701f239547c684e70fae1ea2022c0e91f12096472a80451f0e3e3428084e7068e038c159851e808b0a3c07f8f1702023df412c8e5501063e340748f890a0201b404e80e3019a015425b804509ba13847c584192a5a1b4c23285b51dda15540e78e8b27fa14348858f9523961a746f94045851e04047be82591caa3e340748f890a020d1c07181e11e6e517c02241e1851e02741a380cd019203146a884b700aa15ac2b68563295e10741ba8d4f0dfe194c8d9846712a617bc2c981e1289a182c0d382868567211441681f6851f0314066809d019603a47c4828f05273c5c11dc96904750a3e6ec81ed1f190a267768263aa5e3e2a12ccf8d013a03a47c480f91bb203ec78b81ed8ada1dd475f40e98ad20272059cf1701fe040c11d409d9f1a3e441a381ed1f1202cc72a82891e2e03fc0818dd91efa00ec00a8f8b078e0c3c04e401581fe37640818f7d04b23e34281834701c6005428f88430f220a4c454401582063df407f8dd91f1a140c1a384e70d3a3e1c7ba801504c61f8200ac2b305ca01b414c9159043a005479b8d711b6603a40ed81df1dda045c75f4289810601b47c68347153a09647c68503068e0a3c6ec81011efa)) (q (ReplayFast.packedGroup 6 0x10c248804509c23e2c26e80eb06be211c3e781fd1a22075477686d31f21003e7c680eb000a3a2c021803b00f23e240268f8702ee003c78b81651f163afc2708f611b5a026a026c501009901e607580051d16010c25a85690ae23e4475f800d02121ecc3c887792412026c0948f8709ba150402a8fe2809b139c244804480773e340028e8b008637646bb8f8700760144270800f1f1500ee7c68dd91aee3e1c0758665008215a47c58f9123ba1e4c88a800d800a3a2c2b8805e8013024400184ef00b6003400484b1145e15a42c3831d054e1f7a006c0051c1613bc20c805b08d600342f3804c801b000c02d84ef083211ac0489231001a00ec026cde7274a460c752403ba62e26dc6978656801b000c277923100b610642358091000a1b4ca96834f0fbe0a7c10694e6801313bc00489fd17d2165c00b40099f12016c2778003246210640028e8b090e12dc2ca8dd91f1a3e4c235803d01e214040148079001200343c28845020e20a405980c31d7e15b498b400f883202440018083001e121c25884b71f1237644f48f8d1f2603c46b1850100121e14422882908e611dc00986610166145475f856d1f2200ec78b80c71cad003e20c80051d16003c02085690ae23e4475f81df1e961ecc83f87910f16358c6ec805502ee3c5c2cc8f9f1c25003e7c6804d1bb21664007404d81d601347c48501000a3a2c02184191cbe01e43d6910b0f0a1e1c3c688290f22212c239801301663afc2b68f9100763c5c05f8eed03b63674943809b116a063c2a085b509ba0abc1c2941508c6379c7a640bf88323e2402680eb000a3a2c02180790f1a212c2808785105211cc00980b31d7e07ac2b68f9100da020c0488003017e145407080c782320b8c09f8f84817f3e2428080051d16010c07580790f0a20a423b86611f2502ce72f907f0a0247e44638eed1f2246bc369400f93fa3954075804d08323e2428080051d16015423284dd01663e3c007815d1e2e384c8ae87a8801f3e24048800500063afc2c092f10302144c18b82e3001e07747a18f8481670014745817702ca3c5c75f8e1303a202cc3c7404d88323e240028e8b090e12443328f8f00aa24ac0bb859908ca395478b816509ba384c0f28ebe8083121c001804d017e0102026c48700063e440268983018d013620c80e30b0e16d42e38f8d000a3a2c281804d07f63afa026c487000a15c4026886300aa1192071c4870a22000c26e84ef1f1a3954075850301c63afc4c1804c81c7020c0028e8b000604240ef90f11e960b8c3d9813b0f22384c78b40c79bb202fc24380051d1600f477680e309ba13bc7c6804d1caa03ac75f80c70135038e51786350b0e3ce44ba40bf8ad23e3c2558f8c813b0014745810b0f0a1e1c3de87910322000c0ed81d91f223e14289897312be027205ed431285e46e202fd48b1d7d015e26e84e108ca016c72a404193063762002cd51000a010472a800300ae017c0208e55000a06fc6a883f480bf37840584047998a3762020c00500823e1c0238dd900be3c5c7c6803b0956167c7c7403b81ca358c01d878b1b063e4204ecf751a1e3df202fc20f000901367c68dd909561134332404781c63e3400280411f0e011c00181711f1e07e430e804d1f121244280805f02ae3afa02fc1d11c1e02cc3e4404d896615e40c2404781ce083c78b40418082039407380e31bb101060208f8f02e237646bb8f8c8083013475f804100be3bb42528d630f161f3c68881fa8083013475f80411f12122c02384e71f19011e023805100bf055c6ec404183563c5c0268ebf008e017c26e809b0f2a1f3c0fe81d50081017e0d58f17008e017c04d878f0f2a207c3e781fd017e07547c892831a263e2a02fc4e3013a3e2a026c047009a20bc3ca805f01363e2426e84e31f16161c2da809d23163bb204ec587000a35440d980d4809b41fc3e791f91c1e0134776405fa84e3e32028cd6301ca3492020c5791f2100160028f911f1a000c04e81551d7e010428284ff1f2a3e2c35f8316808302740208f8900be075c09e4041800a3e440f480511f0e3e3402080030966145c7c98dd9004603c407082e303c1017e02f8f8f1f1a0104243800101661e1405e8eb71bb102f60b4809d80a23e1c02f8f8f1f1a01042438f17013a12cc0ab8f891d7e14040e880b310820d7a059c829221e11cc0099128813b37647c68f17000a3e440288f870082121c01d8e5503623bb40e78fa10f9a445404e80fe807703d401d8d630f0e1e2c3c887cf0136477468884dd051102766ec80051f223e340d88eed039e3e843e785791cbe3e22002cf8d0082001475f81571bb202cc04e8f16816700140aa8ebe813b121c79f93f8800b3e34020848703be02746ec80b3221e03b48948f17000a192204ec05f027217d40288f87013a0102059c48701e2140c8db409d89661602028c05f1f1e3e340208487013a3e440288f1701663afc0ab86791bb102ce07a850301663bb40878fbc816706c40598e5480a304f47c680511d7e47e483f878b258605a46ec405182ae01446ec409d813a3c5c0b480bc818f36b48fc40bd8082017c215809d1e2e031c75f8f8d1bb202f496140eda21e07b204ec42b00be010404e8ebf018f055c25d409d83a23e347d087cb0f22482472a81b11af63bb202fc5a3008100267c9846f1bb220b43c48d6300f2) (q (ReplayFast.packedGroup 6 0x376401e8665280620bc419907f0f1a16847a540019d7e3e3426e80051d1604240048f8b1f12104403680071e2e022400184e109be39547c39231035a3bb40eb800d01e203dc6ec8f7d02ee0b3c16b8f8f1eea3cdc00082211fcd00360eb80051d1604247c480071e2e00247c5800d0f6644548828e8f03220b8c2de8f9103d224fc28d8f9505d60bc47be82cf1ee900360eb80051e963a2a003c0051d1600340ea8f8d01ea07f43e69115000e004c02f4007801a3e3407a80071caa00547c380030072137402d80b1001e022c2fa81f900123e2c0028e8b082e015c23385410be252ec1a7803b1d7e4f9401e8ecc807706a408b89b102c226dc1504039801a3e3407a80091f1614240ea80670a45004e7c68f89007219942488012807300247c58411105a01c47c64015801e001c72a8f8d00123e2c13f8ecc801f00347c680f500123e2c28480051d16121c00a8f89001e3e1c025840f09be09fc28f8dd9108a12d441293a91f1d003e00a8f89090e00340ea80051d1612cc0078dd8802b121c0068f8d03aa00247c5841100e233bc417401382ca3e3a007c03d029500367c8800d00123e2c00785071f1215e400281f90301003e00a8f95001e3e140068f9103f200140018013007600e41798db903e6060201dcf9100da3e2403480e88073003c7c281d300123e2c04488350f9203ba00ac00f1f0a0bdc0068f9103f200140238f8900da3e340e980091f1602247e5401381ea3e32007c00d1f1e00147458f8d001e268c6ec400f801a3e3c7c680031f22001c72a808b12063e540fc800f01ea004c7c480091f1610447c99151105a21141af40138006022c4818f9503ea00247c5851701c20b8c17e8f7d016e212451f886f1f0e1ae420b84b323e5003e7c780050922011c7c4400d9f2215a4007800d000e199493e8e54801b3e442b48f8900123e2c002800d1d15003e2b48f8900123e2c0028e8b090e00362b6940300263afa004cf8d001e3c5c0218f8700120014745800d0ad215b47c48ebf0a0212249038013a1023d82006c00f1e2e3e3407a8f9103aa07f400687c8801f3e340218f87001200343c292c302ee3762006c0431f0e0024414910f03ee00347c44009800a001c72a8015009e00240078f8709de12cc009400f802a003c77680391f22076c0028e8b02163e3c8dc87a7221e522c75f8f8d0c0600ea004c0391f223e3c7c480051d16003c776810b000e395405e80091f0d005601c80151f2100e60038e55007202bc0028e8b1f1e001c72a803909de3e1c2a3804b1f1a127426e800f1dda042c8dc87af104e110431f8257000a001c72a803909de3e1c745800f1dda042c26e8f8d1f1e46e4025849d0a8e1ebc41384411e6e19147c940398a260014745800f1dda042c0038e551f1e000c0218f87007202c45fb80211bb246e42eb84db0f4e02d42da919c8073001474580431f0e144c0078eed000e39547c78003055e00e4010804f00b2136c6ec8f370b6a12945168f17062e0b8c14f8f7504420a643f0878925863e3201cc0431f0e00e40028e8b001e3bb408580071caa3e3c8dc87a7009a3c5c0de8044809b00147458f8f001e3bb408581cf0c063e32022c3af1dda024400280031aa20d3c3ab8317053e3dd49118f8512060fcc3518ee31b420f4a021c0070012395201cc00f000e39547c780051d16000c02185c90b8a00e402285471f0e13bc918805b009900e602185c50b92003c0038e55000a3a2c001803900963e1c2779231009b32d42904045800a3a2c0078eed0216381c02185b5070a0014745800f1dda042c0c94043870a144c0078eed000e39547c780051d16000c9458f870096151c0228f1700860c5a022c10b1c0e101a021c0051d163e3c0038e550a264a2c7c3854700960e140078eed0216024400182e305523dd409487a70fba488c022829b1f0a087411082af12063cdc9d290c6801f3e347c780071caa003c7c885130b964a2c7c380051d16151c02580431d7e06b47168f16808b0b8c1c282a9053a3dd2021c00f1f22001c72a8005035a19d40038e55001e3e440d68f17036a172c0d481170a264a2c7c381ef000602440708f8d1f1e013c02184dd008a0aa456789031dc5011624e80051d16151c025840b083e10f47c48825108a1ea2021c0071caa3e3c7c6800f1f2206b478b85cb0a264a2c7c3849d000a3a2c2a394cd2506102c05c8f88801f3e340038e551f1e06b478b81d501ea07f43e8884b00863e1c0079072808703d40ea81fd0fa2212c24e90728083000c662403b82ba3c5a00acdd91f1e3e340028cb71d15004e20c8f2b0b0d003e24880411f1100362b4800d1f21001e7c680eb000a3a2c021800f1f1e001c7c3849d0a8e482400a879300264642003c00f1f1e3e340028e8b0086001c7c584e109fe0eec0224007800e105c0078f8f1f1a00147458043008200ec7c88503008a1f8c26e8dd90b0e01542598f2a8077001c00780050076011e2bc81808077001c02084170006011c04880051d16010c6b1805109ba161c36985b5013a3bb2003c00f1f1e3e3407580051d16010c0498f890922140402284dd09c23e2c048841900763c5c02684ed0da60c24a968eed0ab616d403c8dd9013a001a03cc4190b1e046c70d404d9f1a3e242808f8f09223e443f185251bb22104285815d1d7d00ee28080051d16) (ReplayFast.packedGroup 6 0x1c659485610e02247432e87110c4601c43a086ad0d561cac5238b05113a1dac1d58a5f10ea389c58d864d001208f4295837b1abe224c392814f246e0ca41ba40719b2a2ca2034c70b0c5e19fc46c81b880cf0aec39c812103120af202dc05b00ce01c45e88079179a01a499c800880d3019c0388bd100f22f347db862d00b64cd40348541052a05640c5407980d22d0456c8693110901c6445805a80cf01a456c805b179e222c033406980b601a44458bd080d301a42ac805a80d3158403c807315b201a45359555179a01c46668bd280d315845e787110e5622743f9887515b22f4c03e823d068a1b941948069179a1c2c128809984a602363178eee80fb2b6403c80730ac23334004807d109e1fcc1bc92d5024210ac94d407d975e3a94714407995b2016c03e8bd1011a02645e680790ac2451c5e9409980b601f45e8856115b24ce432d8bcf047a1c44487408d80b625ac046812f1799023602d807d17a22b64a3a805b00fa2f442b081210b2a016c14588ef175e2f0c355873d10f501f638f85aa80e3016c3578dd7175d01a632688c908564b545d7405ba57e005c02d405f8b161cc202dc96b179a01a402d8bd100be01c42c594fd08ba1c342f7801f00620cec6ea814f1aba3c9c31b826b19d25572038cbcd15b201a402d8bd117461a44038812100fa2e64aaa872f14d622744538875103a371411e93330dca1934045c42b25a901f61068f3b17a64f5453540798e662272038c24b27a1016e5e6806900b651145d18bcd15b201a45e98bcf00e217bc9e486870c46515418f40718e761a1c384800900e610dc3bf8a6b0ec6418a034cad900d22d045d18bcd00e22eba034c069012a2f42038c4350d561a541258da91d6501a65d78ad9179a1aac989406780ce2f443468b4104ca19741c183570002092c1398bcc80cf2f443468b4100ce3d6c535406797a22d0413287130d1a45cca0783b10ed6197419082db28d605d41ab86cd050a3e0a02fcad917461c0c31f8b410e261a440828baf0a5a1cac35586df086a048444f80091b2a13d42d98bcf298e026439086351c7a542c7f0834280b7041495f8bd080b31fcc75940578c3e036202ad5030cad013e027862f23da369400b40538d5e2082027c70b290a013a028d3ff26dd013e6d280170c5e3a948bc90930bc248047b6404daa464992025ce1d1572091459840478d9234ea022c6071db1010e317825f04a2094c8e684d9006d01061328000807b17dc903403b823614fc48240398f6a0512019c52b08c100562f983af015e07242c4401381520b72004d2bf001231e463e800f801a041462886ab26262c42004c00d18fa002454c8015001e1a3463d954702360dac2d783d2801f31f4752823d001a2db41ab8b10801b31f40068bf9001e2ee400986b318fe00961da8458802731f40068bf9002631fa00ac009064a2a62009c00f177215840098c79274a1b5458840138ac2003c5dc9147113a1fcc9308b10801f002454c856113ce01cc1528a5118fe0ec48a38ccd08b2229c359881d1bda1a941f08c79061a1aac71a8c51014e23c2006c01318fa158463f9147113a2c443f9876b00122a6484b823d2ada418c1d2400980122fe4039800f18f21ab4123800d18fa2e1c06c400d9622003c63c86ad18fe1cec0048bf900e60df40068b6c801f003c0048bf9055e00540048bf9001e0df45b6876b29ee1b341c08000802b0df43858fd70c5a4bcc6768a230add003e63f800917f231f40078561228e22743f98b112972004e30f8bb8801f0abc42a8c7d16da31ec0098dcc801300245b692bf18fa1c4c00786ad0d5e31e4628862f23da30ac34b872b002722743f98282801f0c4c95f8c7d0e0200245b6807313ea31fa006c70704ed002604a80090d5a31e435789a918a1002663e856100e6333463f4007876e4f8a001c14f0006427c392879b06e9000e7528003090e08a4003865d09020a541a689e900120234047808b0122008c7348e011f7640147fd8efd01ca54ac283882f105a41fc8848ed106d23fcc0ec8cfa80131c2c003862d1d4a08a414a89591cf1001e752901f245a0344114815121263a9480f90e30df63e92001cea5213e000c0298d2f1cce424c8f6822b0966001c67a8efb171a3db2003c00300a634bc8498e67045600d48f680070e160034080920d001227247b6400d8006014c69790930966399c116803523da35f400380250e163c648bc920d001227246a1934e801308ac1168009292e4232004c3d302361ec2003c00300a6427c6978e6704561a8a002c7110e31000e69084b709661144019802b029201f490194a9000604ac37a400383de1b4c1b38f6280033e347c980051d1600046ec803d00123e2c27f80f1095a1f0a000c0010082000c7c78f8d00123e2c0028e8b1f0e012c207849d09be151c21e8823103e16b2001c00702ee3c5a000c2ed000e3c5c7c68001001a03c4001400d80123e2c7c4940310661e340038f170002001474594bd000705746ec4001800200247c58f890822141c0018db70f65000e0048f8b1f123afc000800f2806121c2088507001a0014745810900da001c78b80890006354411291f9283a0d347768f85239e3cdc02484c710721dcc10e82211eea450c89d83ef07d20fcc0dd82e0801f00247c584110a0e36fa006cebf1f1200247c580051d16))))) (q (q (q (ReplayFast.packedGroup 6 0x3b5c0048be30d561a44681409d82ea05dc85d809d0ab202da04ec6ab01b205b4380936b26ce44e444e88a7113e10e411e8807103a02745508b73075e4b945e081cb0b6631da04ec685013902de85d817702ea32a403986ab01b22dfc05b803d0e761c041e887490f0202fa0bbd0bb01b2304c06c81770e1e05d4355855917fa188c06c91d915cd05de0ba86ab01b210e46ca8559181d05d606c810517de04146338559020a2d9c1db89d113a6318c342936b0c220f54453850f0d6e20741f08dab01e6075487d417193620e820b6d0bb00e61ab40b6869306b505b6126803c82d30f245ac414b829600f20b0c15904b5057e71982d882bb46141704159806a18f4151815882b71aac34d41598d4636c435341578c461a2417c415588fa52a430a858482a30f141ce403f8a6e00fca7f414ba27e016a0a4c7490caa05163fd885a827f425c02d413d833a2d541fe8cb9032e1a8a034c76b00d104e636d81338ac21caa097c6231d66092c344925882531c1c1e888cb0e920c3411e880d292a0b6208cc8750496358208bc3b50dae193a087c3b508b504262c68d0280270ebc00941078d5a3aa207fc3af09f103ee1d4830481f30cf447b40f781a2351207acc811e6903c631c88da81df00c40d1400b8d8a002a076c94900e503ae0478f6481d3163472840e5864a294a071cf731ced031e1d78ec681870edc98d40c1804e425a05ec0bd150e03045f28afb018e0df45b093db018642ec4f282312142208406380c117ca02f420a87aa818f02f406190bb13ca31241188c470e1e031c3fd88a7228e1cb42c58c5518861eac3a440c795f6031c5b080bd08e9031e06080e317c9030685d8c2d01822e9462480c716c20ce4074803901ca30dc0758c4701ce0ea41b040eb81822e949da80e9818e2d8405e8c49018642ec4f282310f5621cc44e80e7012a311a073c561228d03962fa8c3d0b3e3422063c0c3017a03045d289bd187a03942fa80e70f56031c61086ed040e084c0a940c3a17630b40608ba50bbe176c0618c2481cf31241db80bd150e42ec4f28231276d039662480bd284a2a1a05ec0bd2a1e2f92038c2a50de2196403840bd95f603045d280bd16c231241db832b06d63114a52880101ca206c86640e5854a0e9c3b28e19047a0dcc71b40e38182187c5d240bd81c603045d28339188e0c1c05e40e381822e9438480c7a90a30f2061c039186d030657d80c3018202545b040c198920efc0608be5018e1fc484b823d01ca1ffc40392130522357c07140e5818e1fc484b823d01822f9462483bf0e2e0cb41a98261048a2a1c1908d2d24fa0e8a063c34d0ffa031a060c0c301ca31241a68385117e230c3f98807103a3a8481e9169047a019406040e598924b8c2fa85b11879031e6248b610aee296c62240c39892311c1c282870ac2249411e80c317ca031c071ce17150d031e1908a190749030e6248c470e1e0e1414385610e56229c40e889d100e249411e83b5215245a42f480c185220c340af8a86817f0cac2048e20817b158462483a707aa1acc61e949f0dda3aba05cc8071c9502de5bf8ca9076e303a01ec03d2a1e013205ac3210ed63daa03ecdc714a101864278861006501360308b2700fa02c4594856100c22c9c02680b1165200f41b5805b15d6223459540b18d764de203ec06114b62c9a026d0bb160a00f40308b27123a01cc004803b164a10e43558705007a0184593836b00b61cfcaa384c129860a4457582af165639bc4438749112e20fc406885309d213ac1c7940d01d61b9c060854e8077530c14f86bb1c6e551c31a836b1f6e01344f7897f0e9a00ec5ae40799976016a030c0790d1a2ca4347806080f31974575803d055e245c595871500f22ca499f889d1136229c40390470ffa207403e8ac9269a4b8c35986b50bea02c402d94d922d240f447281d501e6088a058c03d054a37b459c8eaf164a3c0c37c81051e463bda03ec65d00f22ca499f88a7103a226c8238b2b0e2a2bac03e845921a23b3c1f086b50d6e03cc48d81d5122e43ea03ec03d076229447374079812a1d8c32e8ac90d9a09943d0800080e30e9c57b403d807a4afc594406191162be2020c383008100f639380710ed600f40348b24807b018406c861f007901c6523872700e22cac0308b27123a01e42b08ccd00e6086c03e8b2480f32bac393807900e31ab43578071164901e65958ac9076e1cec3938b270e22245c48d807901662c94342936b0c22227445385f5100e207405893808167251400b40b18be22b2489c810500ca4f1c940805a80f30edc39d8701016101863808a47122e246c0308b250d5a01e456480d90e262bac595873b076e42ec058c0730ebe27d486e8699235501e603081950ac2291c59286ad0e4e2cac8a3889d0fd2530c03c8291288e2baa030cfb70e4e0184038c9a91609018639380171d4a018452386af0c5e2cac73582550452062c593868d199900f63938b2700e2188c058805b0e7e1c442b08701123a245c48d8b2b267e2274451884f10fe02cc3568a470ed60eac52f8e27163600242958ec3086210ec4498335066e1dc4981882b0d664b7401e8668816744e411e872701620c0431f819481632c143b5863f00f22c9c0388439128e002204ec073199901f60ca913880f32ca42b08b2b164a01e466690bb00e501e635685af148d) (ReplayFast.packedGroup 6 0x3f40d98ea482a308f485d883d00ce1c040a88ea501fa06ac2ef81b682a308f446f8913049a3a944f5413980861fcc03388cd26f60d1409c88d0810f06741fe408383f23cea021d0bb100e0204021818f010627340d889630142021c19289ea810f019c0418043139a04142b0818f114e20744f1891310c21fcc0338085011206f411e83451e661b9c3a385c08107010c0c788a7103a218403380850112020c0438e7d02a206fc0eb81b513f6061415281050ac202bc72e41b5847a020405081b50102028426988070fe621d4033834503460414372854d0ac239fa0ebc089010a218473e880700e20f740e741bf811202144308e7d100e01c41ee81bf039f273c0e581c992c24af448641bf811202144308e7d037627ec0dec06700e2061471181048377201c03380810112020c26980a10346041405785611ce506d64038071010a021c0da4151831e201c192863f121a4af40a8418f81fa3a9411e81bb031e06ce11e87e900e2020c04381b283771fa40388083010e237c0d9c313058103f63f48071010603f40d98a0111bd06ce07e87e900e2020c500818f91ba2334044808510c239f44718807257a00e446940fd90c2201c03880850112021c4f589d71cfa27ec01c8a2121c225b2021c8a7103a019c38080fd031e177c02181b31d4a06de47586af10e61cec51041b3811202144308e7d100e1fcc3f48071047a062c47188cd26f64af41a588d11cc6234a021c089010a21840c78e7d100e06a411e8042835301c41ee8ea50365010e26e88070fe606a4021937b257a252c90e89368087218440380710102021c49088fd030240f40218900835306a44038071010a021c490921d036b240487089328353063c044808510c239f440387f300e20f741a28329035206ce4fd81cb034506a603387270102094c128921d030a2d8c7338016831f201c3f489eb1d4a08f40c588df12264af490e89628317020c04389d481fb137444d9047107a201c3f480710106021c35581ab01fa25044fb903d269a258c35981770352237a0bbc07107ba0a9459c81cb02ed03f641e81ab13ee20f40d588a7103a201c03883dd010a020c04390e112c603f40e58b9111be0484699891281fb019c355889f0e0216cc4f14071836601c407e8067010a021c0c780d900ae039c0c5418f81fa019c0da818e836706cc0388067036e036451081b700ce03f48a38a5b0d1a185a0dbc0fd00ce039c0da824b126506d603380fd01ce28840d9c0fd009e285c03380e7035b019c0c7cdcd14b6185a0c5c933262a2602084cdcd0c2d03f6038889d0316063c40380fd0e1a13242f1810924ea068a084c8070fd2020c04381090d5a06a612382c681fb201c07e81a9035a258c0d8d2bd122506b603380d9100e15843b5883d11b21bbc37681ab035a4af44c08ec512c106b603389331d8a24320d5c08901061aac88841a980ce4dcc06c40fd81fa068a0c7c89d10c2063c93481848347248495e896c830b21844038085011206040d192bd0309068e430880712c64af40c0418f80ce015c3b58085011227ec73e894713d5062ea8780670e4e01a20c2ce7d12c906060428089122639f448a410980ce015c46992bd119901c64ca804f1336241c084893d030201c446b41818106021c0c2407180ce2654027899b021204144c486ab120e1da42f68085010e4184859807113160e444ad4109920e2654027899b0ed217b403380810ac226ac9ea80e711ae22741d79061100e1344376807702124dbc71a8e990146371a0bbcf031ded05d638189f882a3258490e89d680cf021404492bf02a217b40c087e710be4494033817513fe25ec73e83a91f8a27ca033d2bf010a021c0a88a3500ce269c0c087e7224a43844bd83a90e761fb40bb804f007227746f58ebb13e61c3406a4181a57e05dc47a815100ce269c041804f140228720bbc18100ce072c95f818f13ba06040a880810112020c4ff81770bba219441f921d054a056450e818b0d5602a42758435087227144f985a70889062e0a88083010e062a0c7c18102a2020c04380af054a062e6718de083034afc4bd81751016219c0bb89ff0302133c4ee4181a57e05440ba91250e7e42ec4f987050bbe22b4355818a82ef4afc04280891cfa42ec4f94151a57e284a084c95b257a241a07bcd7311f9019e08480670b3a42b2033c1810212524c376892d02ee0ec42f68215075a1db4040832126de08e44bd815100ce048407b867301c1062e0278a1c830b34d49d987ea830323d40848f69143a05dc2f683ad0eda091c04280870eae24b412b8d39262a34641cc897a82ef24b4084821528d605dc4bd81091c8e0c3410a876d010a0224041808711ea091416082970fce1b9c194885f141a27fca4085c282ef4af440490a102ee52e447a417782120854a354175a57a24b20a8cfc9257904263b38a1281fb06842f383ad010202140448083010e1dac93a8d270de234746918cdb0a26054434e80fd24dd02de85d80b681ff1be429a85310a66056442c80ff006d02de04e810500e602dc004945702122d9c61193830d22163444e889b114e21d442787fd103a152463386e30dce51f4204864c82130414004809d28ae01cc0b6863f0d564d9c084817515090426348810882eb30fc1b580d6817f2b4c52081cb160502de04e80d90e4e42dc039810517de)) (q (ReplayFast.packedGroup 6 0x42c5ef8797014d020e0418af315c60fb436b8dae81fb03f456841818eca072c25e410b876a335a073c7ab01cd03de01f889d0ac202f4157816d0d5a20c457f8ccd0b522bd445e85df01ee2bca072c2611fb9019e62087690bda019c2fa820f2281019e62085ed02160ea40338fc51861019e62085ed02160ea402780bd15fa0394544824d0d5a019c61c82310bb605042ab818902423902072cc41009e02f457e810b00ce30e411883a707d630c429585db1bc201dc0728c270cce1aac64181830795042e0c98017021631020adc3211ed5042e5d38afd02162a240c08be7030e056c22d8c2682b7061c5f380bd174e2bf40858a8900ce30e42ee815a8303042c1e18a8882172e9c0c0810a8327005c1434181802e2bf40338c39017a1ab412688cb0bb617746188c41184e1c341d683f482172f9c57e8ba7030e5352033cafd03a62a242da89c70bce005c05e86ad049a019c1c28039075206840eb8f0b0392073c0858531026e1232085c7070462208442887490ff602f44e08c310cce118c32a93711dce189c312810b024a064c885818083af019c01c8e850e1a5214620406783a62a2400b80bd049a1ab46278ba7212e1fcc40c88cb03ae01cc672806683af074c5448017017a09343568ba71196425c3f98819189e019c3b485e7075a436410a8e850bfe30820e9cafd099e309c0e983af002e075c05e86ab174e092c46541d79d0a0fac62041d3874e0a940e98be70ed63b720e9c3dd0395035e05e80d7290a02da0bfd0f527fe48aca90817e839f13f412e41c9867e19c20dfc03d2426016a0dec58d001106360c68f3d10e504be2af8741025d06ee0ca813e837319fc0dc41b787a6046ca6741b58d662982071d36d01c506ce0f788c4827f04fc01e41b18c5e47341528f811afa27ba0a1c3b7065620743fd878107c210249bd40b187522b3a053c009009e2fec053824b15cd029e6d28bff03662d3401f889d10ea013c5fd80b117fa1a140d88623131a192c32686ab08562fac8358143014e30042668ae71a2a01f45ca41b39b4a2ffc0278bfb01622ff439b8ae68363013c5fd8a7515ce04cc5ff80b117fa46c443e87fb297251dc5ca413397f629d435680b11c622ff2058cd79131a530caa3863501622ffc099836b055629d40b68bfb0e16154c02a8cd082672e5435d8c0115ce2ffc68a8bfb2a461b3a02bc03f113a15843808873199a1cf402b40f19632176c02b403f81e200fc4b38132807f03c43b485610e5e162caa386350d76239c0a781b1036a00fc684837f001606ca0dac78311ce1aec31a95470ed255349c5858709060dfc0d9c6d10d6225a20d8c539083e55320d6c339079a09b4a0b413382661c442b0872f228e31342c690bb191103c685d80f0835732940b68ab281e31584397858b02661c448a38727146632a40a78481214603c49a785370cfa44d406784b905dd025604a8a6f00b6298c5388bbd1d9629920d4cf5915a9068e3a383e507c20b240e9860e800f001c7f3418f800e43ea0c5c0070fc9061600387a28303001c3bb4177800e1e920b8c00723950546003879c8273001c88c4109800e1dca07fc007218903f61188b9f0f2e2e8207bc4d300722d2c1ed40e795162a0466c8a82815b09b4361408d807a482c02d40838d82016621a8c1c80af016464f805706da30ea02fc059193e015c4458c3a80b32c8c02c8c99009e324a02cc059155605b4aaa86851af2327202cc0591c5e0c943468b5d193901660568c991d4a094c128823d0e16015c61d8a0506ae2dec3cd808c80af017c95f8c9f0d2e1cbc44e87f301ce326402c8b7b1646092c9749097106204845e58aab00ae294460583b10afe47f40418c5e80b3039c64c92bf193e1a5c02f872f00b22272073d2bf090e005a02fc05f193e1634073405980b22c8a056c0ad01cf42ec63b40ad964602b4591863f193e4c4c35686ab1556317c07389671925039e2178c92815b1d8c4458c3b086e02b44ce8b7a815b3acc3fb88790162379464e40ab883e109c34140a1994209945be40898e2e4b9a042c3a90be60c947a0858900ee02aa00ac121002902061d481a11e1618bc02a867f02e101c6382906e80cf2e9c7da8be68087501c57f400780ce001c44e804302661c4430b80e71af2285a021c007113a06b2003c04300ce022411e8139000e039c85d89f6800f022411e80fd0102108c3b281390086019c04280a902121cb42c5807107ba072c0ac830d074e0a940bb86b305fe0f6437d825f130e250400389f6810b01c41ee80ac8103201c03880850142020407b890081030284044823d027203f402188070fe6019c04092bd12c624dc82192550b16048475281a3020a03fca3640a1811208f409c8043100e019c07380a1257a2602050d0bb122502263f98089014242ec489937b12810426033871321762502050c0430fe6019c0738133273a24ca044c0fd00e20f7404481cb0272028441e88070212068c0d581c8821304e4050854101fa010c033807107ba020401d8108814303f404080a1036a0b442f2870b1f72132a044c089010a218473e854100861fcc033818114064dec07389428273022404288611cfa150407e804300e20f740338ea5027206ec0c28a0301ce02b209cc089010a218473e80fd107a201c03883dd035206ac0e740fd8fd242ec0a881390316) (q (ReplayFast.packedGroup 6 0xcb4012810b0022530c148940d11fe201c11e88191d4a45a45bb827900fd0096016810b002202dc6f09485004a29a468a8a44804b042c08a8011004a01b45638ae90d260c4c12380d7017901b601680250022042c082863f022a02dc6f080b90ed21c3c1269391014635e46034025805a042c08a8011016e17b4a428769167e2e5c56b938d26fa162c07b4011821600fc453881d1136411c451887f113a201c2b0834d0e1e045404c816501fe29dc4708a691b7645a401292d303aa0bac079850f00da05444bc91050022089c0c884ae81ff042c01f809902ca044c07f90bb1136411c44e85610e7604540b6845515ae2ba48e88dbb25a6287c1b84165805a02640859485022605940b68c8c82cb00b4a428aa281ff22743f98aa5178a52e458e4099a17600b408a8de1180600b407f8de101320ebc0b2925d0302016a0b2c0ff0132042c01f889d0e7605940b48ad7175a1e5c5db416982b20ebc08585610e1e0a9416a8a5082cb00b46f08c8c81ff02640b4816480db0ed4a06838f0dca0cdc19a81910f8a442c43780ff02e21ae4036866c82d30e141d7810b007e227440387f30ac204543809097227e08f4090837902d2015c0c685d9006505a608a810b02d230143558bec82d300fc44e88070fe6158438783b500661d3431541658132042c01f889b208e227440388750ac2045458e8ae9161e0ed444686d706c62c0a04cc02d002e427c75280290f3602620a6d147114e207444d9047113a201c31490a91b764b4c8b4802503b60bc4079850f12f1045608a810b029a02d406c4115805a042c0a6863f075a04520a6c14d13520534752950f2a29053601687bf191904561628f5081af451c44e880724a6035c1c5410b9642045464b824b02150516355873b0caa05140ba410b829a017c0858c5d022a325c3558b2102ca38845bc41659642042c62e8115192e1aac0a6805f11962f2439d8165075e05340858c5d022a325c3558703054a056430f8a511c3225746044165829a2c840858c5d022a325c3558aa9049a3c5404b85570dca048432a842b086a10e4017855d18e9056e0169484829b042c85d9472822b044c90e8b2102262f24a878c0929ce3a941a4805e822718bc0dc4111805a04362f98d8e821700b42f98d8f02162f2402f8c09076a0434554845b16410436590810b1792017c1248c08821700b4a428c9082030ea419c8dc707362824154819901c103de1db87f10fe6411c40c851d25c5039e21b802e81af1acc6d340bda28e229c40e916d28fa546a05ccc5b08fe1ab4547406b81e61ae4444886f02ee0614035835080ff503c63487ff0d6602e203bd4fb2ab500b60168dc0808f03740668dc8805b00b403f837b005a35d42b080770e161c2412b8046805b296c016407f80fe01dc6e5870907061c2c12b8d3b1a0a28e4a3f804b076e359a03fcdcb0de201fc17e82fb282d01fe385807727fe095c853952119fe181403f8195198101fe03b90a72a424ffc67f86ef005a053c25f807f005e1c2c12b834d061a1c2405e8d291a621b2468284ab22fa012a05ec6ef005a12fc017870b04ae45ec38680bd1a8e337c68684ab094235b46a48d410f6605cc231879119f2137470940bd8dde00b425f802f214e1814a9093ff0e161bac384870d0d9206f44f6813102e6361c2c284a123b635fa03fc02f0e161d4c3868d6f198e128424a8d691ad6118c20b87b6805b1bb4640802d0dda02f406b807f2a4e33fa03fd56b00fe37d206bc02d02ca02f40168101144d02f6016810100ee43d40a680bd01ba1bac3a986ef04120f140fa8df524c62e4a05ec02d020201dc0a680db0ea21bac3a9874b0dde05bc915817b0b0606cc0e2407f8a3234da01acf1b10e500b601680770e161c2412b803500fe1d4410c870b00ee095c01680bd04f61c2c72c40bd8e16095c38486c91c1a330203fc07f00ee1d2c8bf870b0e12095c6c58383214e34ec3028e590d9101fe03b86f1005a505c1f882fd21ae0dec8bd870b04ae1d2c37786cb00fe1e7c9c5407f8e161c242d18035892e09ea016c077005a02f417d8271003e00d42d1870b0e961c24386802f092e11a46c08cd50d8e123c6c2402d85f61bac3778dbd0202007c016807f04ea0c9c0a788031aa605a205ec2fb00ee09d491b80d70dda0dec05e86a681af1bc49e983f11f4902f617d90a722f61d443a986ef029e4e2c9e9817f06ba0442051cb6521860452043c1430e91020e1258715025e099419583b7010e45149d58113010622e2043c3b706561c543118703244224d445f88c11186093c12186430fe6224c4008881103a19a492a810d116e0f8c20981d1000d020e08686b70d6a062a017d2bf005d019e05180a914a20ce46e38fa7010e38fa019cdbb03f2042a017c017017a019c01780d7016e083c302402f80ce005c07b808301ce17cc85d802f02b62a140c081830066133c61a41838ac242dc519888d29f906061528084806701cc033803f113a21844278033001905762f983af015e418407e80770dda28640ae936f161204c46cf415b8ed6056c54240fd8636110a073d0bb00ce005c041803f113e02f4380823100e620843558c22810703dc01f889b208e22742b080bd046217b410785a91d96039c6f083af0dda01dc722818101062bfc61487971865020e05e80fd100e1fcc43a82310106) (ReplayFast.packedGroup 6 0x62460981ab1d624a5205cc14f2176083410782030172058c03c8127035a26920b1c58b037a00bc851848102c502e6107803d031e00fc44e87f3041a082c0fc80b902db04fc125818680f3083c01e805b217600240c7803f113a213c40387f30ac2083403981f9031605b4669819300f213c400a8c5917de00cc6334193807a1fcc02d813f0c8e270a05cc1270171062e107803d03f2080c10590bb041a063c0c8803f114e20740a7807303163034652833924960f8c09083b1172233741cd8fa52aba00440bc8d5b06c217d4aaf41918e4e00320c7c20f07520ebc0c74079956601e453c418f807e22740c6c7f30375062e60680791949061e6508711181a158476783b119ba32946dd805a830b11f4901417f82fe305c6a68ca282ff2cbc0bf815b194505fe65185ed02fe060e1d7816482ff2f5c1ee8cb129aa2ada063cea3053e031a0afc1a10bce0a940e58ddd2922255c1e240a3875a028a00ad097227e08f400a402d805a057a0bec02d20c105de0168e1082eb00b446c40d5805a03520b8c02d1ddd05be01692a6813f00b404f4169805a0fd20b2c02d1f710546016822e827300b4a984123805a526208dc02d12b104560168926821b00b4938410b805a527a084c02d27cd03fe01690da81ef00b491740f3805a0dda077c02d20e903a6016875681b300b437f40d7966e0cb45ee40c39b8e41a205ec02d0df2113a05ccdc719b902361e0808c813339b403240878bca0042032d0bb013200bc0248691010e019409080d7020a030c07480bd0171030e0828691228e226c4539047103a036405c947d0a5a030c1db934d05d6290c48883e30a1e0c540ea818e81b31a442c68bbd017a3894061850f01b1035e01680d7009103a601786910e261cac44e87f324aa2c3458c80430dc1019603280e3805a035e6f080b680cb1a4403280b9020a02f62c686911ea61b7c05e932e81732b145b993d514ad019605b820f0d221c4c3958105113a226c45388750ffa207406b8065086a54f432886e501c602e400892af14360f8413c835281c71a4434540658d221c4c39588a7103a2274427880710ea038c21b8ec30ca2004495780e91482019456940e99062050c54b40e3960220c454640d9876e1c4c39588a7103a226c3fe80d91482242c49783e1117603cc188818e81af1a44389872b11361ff4453817d167a339c2c680d8817b2b0c4188a5481731a4421a85dd09e9026685d802f0092021c05384370b1a02dc04c80b90d22041423186e117ea167ca3c83d31676403205cc70f0e262d5a04cc02f00921a4404380112176029c2c68ec310a6229490a91f716ad012685d8087009200ba030d4051571012602480a713322d4c5768c190b1a0cac04c92bb113a226c09181250fe6201c42787fd00c204d45cd940f2622401c4cb82f5043e17d40ef80b880c300b42c680991136411c44e884f0752018453d80e917e217cc7dc8c0c81731acc05c84f1085a001a05cc01104d21f540748bf08093012448f8acb16622c4c1db858d27064c2c9889007114e0754287881d28fa03cc175818e809300b405c80bd0752035c04c889d1136229c3fe8049290a2df2024c861109e0e14380871306564aec96794ed009203646428ab9024603a41208c6b00720044727852b09e2176c216887302120afc3e0883926a2101c73e82b90b7d036695d832b0e2653b440e93591c4a0edc988899728fa143c17581d501e6408409c40d7805a527c0de40bd805a02e409a80bd0b1616340de8b6f190a2a6c5dd85ed041e035c49d8fb881af17b43f988070e363a8481e874f0562534430c40bd826a026444e889b114e1fcc3fe881d1d4202f45c48e89168502f61f08279281d02e61d780b9026a02f404c889d114e1fcc403881d1d420f8411e830d05b20a449098b4302862f6205ec02d017902e601680b9017b37840de40b98132227444d88a7208e01845b781431909018642781cb1c9e0044152852b0bb6330c0308c6b16d237e440a8f00816717cc051c02d1dfd02667838470810f00b4086808680972e240258356810f3d4421980d9194a00bc21990bb037a00b401784331e0e2274427808701b21dac46c8c610012330c0084087815e073467940778cee01da001c011010e18bc00186a10236427c7498d211d4a18bc00186a3045625fc2238303213e18bc02a82330e9e1d34690876b120a038c0d389b1135e39c474a400381323a4c3a7874d0c5e01546908ea50a6e000c3b58c53032e4b8484680e2813334847498447010e1d3431780551d4a427c08d8f81045613da043c74d0c5e0154752909f0896134c7328201045608cc01b94dd1e5e03bc0d38db91d023bc2008d2bf002101fe1858ef680db1cec383808680bf019c2114025876a04a2008c05f02160044012806d055e044c5bb807f178a0264aa88c94813301b4157807f29861aec31a92b280ff00b4012806d055e044ca428c8c80db00b4012807f1bc23234036807f022a0044192909f0166487431794e7267a0e0c01d8b3f05ce2f1c000406d805a01fc6f08025013201b46468099021604540088325213e02cc01d8ac703c62c7a04cc02502160454008898f180a2d3c19280b300765544603407f804a044c552406d876a042c387806d124a42a43be823d0a9501b6036807f0d1a042a03fc02d154e3784647406d876a)))) (q (q (ReplayFast.packedGroup 6 0x359497486e706620cbc21b843b086204842a3802f1722004479885f913a2001c2d1811c801b00fc44e884f0e4e0224017802d00223b0c0068081007e22744278089005e00b40088ec3014e003c02683af100e1fcc44f85610e0217b40ad83591602315c0198baa805b0224017800f009a070c01f889d0fe600b402c926100be233a016c00f009a0ebc06a8089005e06f431f84630102158404a802d1fed02562319022805b003c1d785e70c7e118c0e18a111d5a05ec0bc8173046a14dc016819f1ca60aec796800f053e1f7a044c00f00ea01cc2b08089199a4c4c59540898112003c02681c3007e22743f9809d012a003c026803f113a1fcc04081c30112027435585b5055e02fc00783af02de070c01f889d0fe6158408c824b1bfe10ac1a28121065223ec3bd8b6306ce38dc0a38640813b1aac586926102be2ed2044c00f009a070c01f889d0fe6227c380801106b2022404e8b0d24c22ed204ec05b012b345401e408980be003a040c0b5001d01360268081020a158401f889d047a359421592d5001d0206007858906f20a8c09581311d4d01360078075009a003c1d580b2801f18fc007804582223d42021c3ad0be603a201cc175002100762e78010801f003c31f801d031a027200ec0810086011468a8089003a00e451e40458086020404e87f324c22932021c043011227640078df70ac2027443a86ad012a011201cc5610071011604e80810e7e010c044856110624744356800f1bee0114017884f0c7e0f6c00880f11d8600e40994081808602240078df7008a158404e88750c7e0204356883115c2333405b81a907b6176c00840b793b237dc2b08095a78a26fc3064081812a42ec5334043808a02242b0809d001e010c4188081012a42ec0d440818fe64982022c0450b363af2022cd790bda022401f88a7103a0274007804301020114a3d81f9040e084c1f283e3061a23541b388ae808b02740228a72811318fc044409d8c7e227401f808980ca259c05b40818fe620c4126937d0ac21a1484b8b44808b010c788800f0c7e1c0402280650bc2004497b9130808b003c31f85612aaa352c3cb90bb0265010e85d801d001e010c5728ad3161a0ed44b3802f0d220222021c00f00860114053843926ce35e457740458e76003c38080811032206c40e8873113e01c401f8ad5008a2b12021cae116321cfc21c85df26ce1b6459a85590085020600780810e7635e404e8ad5157e2b742ef9380813b45a418691788103003c2b08ccd0bbe06a401cc3b50101007635586ad14821ab40078105007e226c82385610bda1da451d8a3d149a36ec22f92d2801f42ec00e83a902161c9c007401d803a17b42f985e7013a004200ec01d0752059200ec127075218fc01c809d0022068400e8f0b039200dc0108566813b02dc2a080730b6a2a4402b4039816e00fc44e8861109e049c1d4803900223b0c0178453063202c41e7809d039200dc07c811f0df2082c0a9409d831206741cc8e091cf902268a388a7103a501452040819b56333430881f90bb251c203fc6ab11f101ee81f8cea80f33a9484f81b700d702040894045876e1c4c1998079008a200447283551f3a01ec0448899100a0bd440688071186206486891690a1e01aa03dc713008a2004472889f0e5617640c4807f002254a403d88e480ff16dc03dc281256901161db8809118201141c690d10b6e004203cc3b700f2004403d880911820e342db90d080f701e400883330e261d0c380889f10021cac472865f0cc6220c2dc808880f30ccc1db87130b6a011444f88010e5623941aa866323160222022c3b70bb22024460838d071643447488189052217d435986a8805b0ebc392833b01fe03dca0b916f0059008e02b8c7328ea0dc2010c021041a0114032820f013a30340228065041e02741d4820d026a082c10181f916fa437c0118078804308340228065041e0274105820303f200842f98319248a114c6068163076202c409a4021817208340228065041e0274105820303f2008437d86f30c7a18ec03d813500fe179c8008163181901fe0228065041e027410681350b46082c10181f928723034272816280f7083402280650b46049ca3189f100f611f425c407b934a0aa403f839a804300841068727008a0194107809d0416080c0fc807b07a604d464080f5134a0a7c5b8838302c634147aa407b804208341058203024e269415480f4804308340228065041e0274105820303f2034c7818c0d0042058c09a80b109aa0d9c3504021808a019403d8021003e07e4107820d01a6082c06f87df0406019404e8c0d01be034c393838302c609bc09a885904ae4ffc49840b9841a1c9c0228065041e0274105820303f21bf429c8c0d017205b41d88135024e3a54058839b055204ec03d838304ae4ffca7d893082db019404e8b7d0c42437a05cc065013a1bf405c81f9181a49740b1c065013a2df403c90de81730ec474c813480f319ac72c4045807e227442790bb041e002405c8079008a058c008847d005e16340c3407980f2083c01e818f007e22743f9820d03f205b203cc0b9041e053c85d848302c601e42c581bd25e224e401741638172083c85d8009031e00fc44e884f029e01cc10681f9008a004429581630bea16040c2858b005e061ea1e818a82c70ce401f88a7103a227443085bf1e62) (ReplayFast.packedGroup 6 0x52da056c00113bd02960008a36814300045ce409f8002304204ec00116d502660008a94812b0004585408d80022fca044c00118c902160008af08103000456f407f80022b3203ec001162d01e60008a9e80cf00045584065800229f2031c001157901860008b8080bb000460f4059800231ba02bc00117b9014e0008caa80a300045c7404d8002322a025c001176501260008a6e808b00045a3403f80022efa01ac00112f900ce0008976805b000459b401f80022972006c0011495001e29880108003003400380011d4a0944317909f0e4e005c3cd817680030034a87800d000e3a94a738291047a000403a808c800f0034a878006801702bc0ae85f3075e4cdc0a88448800f002c003801e801701d40064007801a0abc000800b000e3284503805b181a00f43469551215224945be82210299007e006800700ea329200cc951018d003600680190016001c00f8b31195e012a00fc01f001a00040058007005a00cc5ea8b2d065a0efc15b8045182900ce016801f001a00040038dcd2aa222742008ada805b003400c80010016001c5658b4314722e143468924803f003400c80010016001c55c8405156900363938069001a00663938019213e18bc00b81130f36043200cc0190be6028c01f889d0fe6001c01a802d003e00ca01ac007003217cc051803f114e207445187db113a1fcc2b0800115b629b45cd93e1280a0c4c146832901c9006600080071c9242ec01f889f0e023d4400c803514da1d640294035807e227485d8001000e39247a880350fe6007c0164035800e1c0474d8034803f00fc453881d113a1fcc2b080071f6a29244748048803331ac5d88a93160e09245f8400180021c9c009d21d213e01aa000c0130032002c3938001003e095c1c1804d246e3f52026c0130002007c39380190706095c005804d0dfa1bdc0918fd4809b0ea458a839a8003004c000801f81763d42000c01914620ea4085800b000e1c9c1c180a10001004e00c83a9054a004c18d832106460f6409381cb03021bec12f80f50b0e06640f8839e80270a941d4925b1e821d94009815f02c100661d4810b007e227443083a911da0ce430f801f00160164028923705560aa402b85e7034228341c983b1079e01342fa831d0ba60064319911b09ae0fc449f806302d624c202bc01f007e2274430805900ba01849df805680c3007c01f889d10c2016402e805105560ce40b8404d807e229c40e80071122013202ec6f900ba067407c405d803e00fc44e886100b2014431d86f905560ea4476803708ae015e039805708a62552028c03f114e207444e8861000e187c19c801f07520e841cd8189033a06841d8801100a21acc35186a51dc61be426084571cfa2a6ca0280a680b30ea447683390c3e072c15280671f4e00449b28e35031206744a886bd1c7e1ee435286f908ae130473e8008803f0ea40058e6d00ca187c19c88ed003e072c152805f14a23de47a48075010a059c42c86f92021007e73680650672002c1d4801f0c7a1d6ca0b80591cda019419c800b0752007c31e875b0df2095c47686cb0e9a018489d805d01f20ff2030c059003e18ec37c83a91cda0194085833900161a947a483a11c2a404202cc01f0de61be473680650672187c1d486b302120ec4028401f875239b4032861f0672002c02c801f0eb601843598fdd00a1018673680650672002c1d48059003e1d6c12b86a30d961d34a0b805d803e44ec2b3911b07e20e8a02cce6d00ca0ce402c86a3055605c202cc3a91cda019430f88ed06721acc02883b1022a02c2028c03f114e20740038459009b018460c4049a12e08fc0a64023875e05a200ac453063202c2005c00b009a001c2ac80488017002c19c8d5500ea0052010c2cd29861aec3b4951d0da1005601f889d0fe6201c00583390042008c01e801500b5008e00583391aa9008600583391aaa008c02680208047002c1d7833b009a008c3a6805d00461c8c028805880bb017412d4059875e1aec005833d06760b84054864116b901463a694c3075e239c1678dd1070e071c0cd895080470ebc07485e716b9002e0118051075e002c31a8c81021a046c01f889d0fe6016403c80c900fa17cc0578e7b0242052a03cc02300a201e41d7800b0c6a3204086811b01c2530c15282a32096027c2f9863321a901e631a8c810196036c14f86dc80b3008c16680518046002c31a8c81009a1c8c06c805100aa002c31a8c810e46036406580db054e09b405686dd018615d202ac5eb0d761da4368861b01e6429a028c03f113a1fcc0dd803d032a0ea4080834b0be6032c05281211611008e31a810d12de014402a804d12aa008a02ac635021a25bc39180d911ce056404f80a9009a001c63980110a5200fc44e88612a8e13042e08189004204c40e0405180ea18d4086872301b2013431a8f512a8e1da40288424809b18d497994c300aa460497994c30d760b2c3674033957252e4598402d800e29eca5c8aec801f2134008400d8c5e1c9c04c91ed00f1001e85d800f01c6001c03a800e800f158401f889d10ea003411e8081009a064403f8bef009a003411e8561007e227443a819100fe1fcc007800713c22c3484b8345176a1b6c0338a511ba638d2003c00d032201cc01f889d047a1fcc09f803d0672003c1d78561007e227443a807f114e20743f9804d068a)) (q (ReplayFast.packedGroup 6 0x8f4a878059013a1c9407780bf11fe2d94148830d29ce3862008c0f5002204340858018802303dc00e8011023a046400c400f87660ebc002800b017e003c000925d0d56016407b817d01ea20442fa801d002204740c481191142254411e80c6801f0d34002950f213e00ec13980410195002ea87800500be002c02586ab0002013c02d400b800a002c02c804d0d56000405f8d211d4a0ebc215823d0012539c3fa829105a604849a393148017001400586ab0002013c017400b80ea0222002c01f001e002c00289a900021d1c05f832d0042013451980e70aa20ebc09085f302ba02bc07e8f571611008605f801f2a1e003c005810f013d007e00789a900021ab4033400f80160e1400289a900021ab44ec802300f2018c6fb8a29023e003c2c58ba8801f14ac00080e7070a1d1c3a0800f0196188c38a80610dd1003e39094c300420a9c02a81388017002c0b483af13520004356800e801726a400086ad0016003e00980488017017c02d4005801615640658005003e543c02f80b3001e014402f8057066601741328ddb117206240fc89da801f007c1d781690016543c02f80b30ab2032c00280cb135200043a0800f006602840228083017d003e00780ca80c30cb405f400f93520004311800f00c1007e00589a90002156406580050c461ab4009804900c6035400f800f86661d141328cf70b9a1ffc2fa85bb001d002e4d480010d5a002c4b38066801726a4036811b0016380c22992d51c6e272a036c63d1c06069434f858880d723fc15a8b6480a71be407f8d7d0835011e043811f09e500de06f8d56804f00b42ef80bf004e056c01b8b5b0d6617b405f813302ca028c042875d20c900de078802d0e2a1c5c0658d5500fd00c605f88ad208e223c3af807f0e2a35540654027804e35340424027876a056c04040098bda03dc39e85f1004e002438285d90be60224009805b005e22b4892809f076a1d5401e81bf07a204a446582b100cd00be04f86ab0d5e00040338ea529ce0d2401e402781ee004c2f9805700b200b4013800101e6428493040278be60164052874d004e1abc03180171b1a3a9431794e70d62011c169807a804f03dc00980d70e7a17640138096802b0254025813b1195004e02f806d00d6001e00a800102b600bc00380370e7a004c2f88dfd0079004e048815b00de000400a809f002600f2017c02f0196056c0188073006e1cf40008157002900be0ad8031012201cc01b873d00be005400086ad0ab2039c061802f20f500c6037806d0a5e3ba402983bd1b2e00c4560400780e6017c09a80ed000d01be30f80c50e4218d405d94c32a8e1aec01b94fb015601bc0669342818b056c85d861f0002032c01b80910a560184097803c802b056c00a40078752041400381370be20ea408280e503922d7ca0c405387524f141de848d01d604f40e4401580be019a009c0370bb6014c00a83b10025005600a80c50192027200ac24d0d5a00dc029806d0e7a0ec409f801501cd0326062824d0872051402840c5849a1ab44d0873d006d026e21c813e80a71ab41ee80370bb6026c0ad805281371ab438280370e7a176c44387ed115a217c12683a90672004c8d5813f0aae07e4073812101360e840c481411cfa17d426086a70df24e2204dc2910732406c69a4013867200dc2ed87050e7a0ea41ce839b03120a4400980010d5a093409f8da3115a221c0a08439087610c418a885f0fda39f469a850904ce026a048c15b001100de082803680db1cd4093403781ee00dc04880c5019e0344069812700da35344914037875203dc07480c901ba072407280e10dfa03fc1ce83a1006e0c0c48440e1875203dc07281c90022184c07040dd81ee044c06e40c981ee03ec064811d00da048c28d8e0481f70ea415483a1073e1bec1fc40c981ee03941d481c9019203862b380fb006d032607b80c900da07a48f240c9820203dc1d480e1020603241d48115112a0e2208ac895073d0386070831703ce28540084101840a0842072c101022a048a02fc07500bd037607a801080bf03740728089243a000435580e5026a543c02f8a5100a603c206ec1050752017c152839e80db041407b812a80a7014c04f806d00c1033606e80cd01a6347a03bd5472986366403b9298827f1c0c0a4413b8002092c07880c2826b177404441338e7600b2098c087023e04aa017c695005d04b62da860a80231744008412b8ba60042091c5d50021047e2698010823b135c00841198336004208ac4d90021044e3008010821b181c008410b8c120042084c5ff002104160d08010820314f400840ff8a7e004207bc5e7002103d629b8010817b02f421f40f38e060d62023c0d3008d02fe05f80010d5a0034078c075007902fe027803c817300f402d8195119502a6196832b0089017e85d80b9074e48f40af82a501720e9c16c831b05be48f4072950f01e2017c05487b107b251fc2c381f08173039415280750172427c0d840b9aa1e02e400080bf0d56022205cc1cb017102fe00094c30196188c11e8073017e195204bc097005903c61a0840281cb0e9c90e925d0301038e355800081bf067c0084001800205fa06bc00101ad036e000953881b3000476d40d58002215a065c0010259030e00086c8817f000465e40b980023c5205bc0011c7502d60008dea8167000425140b18002) (q (ReplayFast.packedGroup 5 0x4c75280052a1e000c4658015007e001c02440099a9a0012003c00101b6026a002c011000a001c00980f1001a00b4983800300e61cec43988191f6a0202003c0050012001c03980031196002e11e8ea501850026002801300b5001e008800500e6002c983800300be001c0078009016e015c3a4814300890026004805f0796048401a80b7002e000409d813e802f053c39283af0052005c3cd8ea50b46363412981550a7600dca6f812d0179003e0018011000a01cc02f80b7065a0ebc00780a5012e04a411e83b1016604ec01480170cae4bcc3cd8e750fb23632007c3b50d35001e02f800f00210016008800500fa001c03c805f001f003c01f4007800a013403e804f0022001c01f80b129a9001600893070032004c01380950036176c0028109184206bc098401b805a02041da80f102661da401885f5197d006602780010ed20044005800300361fdc3f887fb0fe621e4823912510320074004800703060064024401d809e000439f807100ea00741da94d922d207e4186801f013230843b088ae803f093408b401d809e00043b4801900c5006e027800124c2004402780010016000c00d8009000e060c024824d003a0d1443e846c803b1fbc40e804f0e7600041269377027e04942ef83130345006e00380568023021400980a1001600440278769000201d4032824d212e1fdc43c80199252041c06540118026028402e873b010a4c1c00180730e921fec00892610001004698380130006017439d80730e921fec05080c10109002e005801900ca029c045801101190066005805d0e760214053842b260e000c00980a129721fec0388749011a176c023400b8026002c01f804d00fa0cb41da800f056e01e2007c04d076a000c34d807500e5002e00980b708564c1c001800b010200b407883b5001a003c2ef93b6801f025400789a90001003e04a800909f6024c00980f1001a00b404083b5280a5184500400b8026000c00583af00ea01cc045800f002310ac21c8d210001003e05b8059004a012a005c0130856348400080e712ce000c03980b8800b05a403940038006002c3578005016a02fc031862f002601a433f865700920194a6193a5047a06d4065400b800a000c05a862f00b2026405f801300d2195c06c808d047a01aa001c00500be002c008800f0006012a008c0ad213e038a007d50f00160014008800f00060232008c3af011e006c015925b1dc603dc0a8400f8016003c07b801102f9003e00783af0016001400c400381ee05f4a8780050d560004317801700a6000c6be838301be03e200cc0f702fa543c00c86ab000218bc00b80031afa046c1c1401981ea) (ReplayFast.packedGroup 2 0x4afc85d80070012004c000800506f602a405b8073260e543c00188212142002c1a24007801200f2000c0052a1e00040348256800300143b5950f001201cc003802d001a1cec752800102ae032c00980431aaa1aec6c980771ab200e2003c007000a543c0054007800a044469e800900e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34724 : (runProg 6 (evenMask 217) (s34724,get4 s34724 0) p34724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h64 h76 h78 h84 h90 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7755 u28 28),(R u1 Z3 1)⟩,⟨(R (R Z783 u12 12) u48 48),Z4644,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1654,(R Z5616 u127 127),Z1654,Z1654⟩,⟨Z2429,(R (R Z6846 u28 28) u116 116),Z2429,Z2429⟩⟩,⟨⟨Z194,Z3787,Z194,Z194⟩,⟨(R u20 Z977 20),Z5247,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u107 Z1799 107),Z5774,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2663 u116 116),Z7062,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4259 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5363 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z6134,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7367,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4419 u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1439 76),(R Z5492 u48 48),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2237 107),(R Z6622 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3339,Z7582,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3627,(R Z7808 u104 104),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z4691 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5655,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6884,Z2507,Z2507⟩⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,⟨Z1054,(R Z5276 u127 127),Z1054,Z1054⟩,⟨Z1831,(R Z5838 u48 48),Z1831,Z1831⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7156 u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z440,(R Z4291 u90 90),Z440,Z440⟩,⟨(R u120 Z1223 120),(R Z5395 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2053 u56 56),Z6269,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7438,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4451,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1498 u125 125),Z5522,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2276 107),(R Z6743 u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3386,Z7614,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,(R Z5197 u90 90),Z869,Z869⟩,⟨Z1738,(R Z5691 u48 48),Z1738,Z1738⟩,⟨Z2564,Z6900,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z316 7),Z3883,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R Z5315 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u120 Z2857 120),Z7221,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4331,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1280 121),(R Z5424 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6370,Z2136,Z2136⟩,⟨(R u62 Z3181 62),(R Z7502 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u78 Z699 78),Z4505,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1574,(R Z5550 u127 127),Z1574,Z1574⟩,⟨Z2320,Z6786,Z2320,Z2320⟩,⟨Z3445,Z7664,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z5222,Z917,Z917⟩,⟨Z1758,(R Z5732 u48 48),Z1758,Z1758⟩,⟨Z2619,Z6988,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z333 71),Z4221,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1128 u118 118),(R (R Z5339 u90 90) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨(R u57 Z2944 57),(R Z7290 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4379,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1375,Z5448,Z1375,Z1375⟩,⟨Z2188,Z6502,Z2188,Z2188⟩,⟨(R Z3235 u64 64),Z7532,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4552 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5590,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),(R Z6813 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R Z7718 u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),(R Z4650 u48 48),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1658,Z5630,Z1658,Z1658⟩,⟨(R u107 Z2440 107),(R Z6858 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z986 20),Z5256,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1819,(R Z5782 u127 127),Z1819,Z1819⟩,⟨(R u20 Z2670 20),Z7087,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4266 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5368 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z6170,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7386 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,Z4427,Z599,Z599⟩,⟨Z1464,(R Z5498 u127 127),Z1464,Z1464⟩,⟨(R u107 Z2241 107),(R (R Z6682 u104 104) u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7825 u104 104) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4703,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5662 u127 127),Z1706,Z1706⟩,⟨(R u57 Z2521 57),Z6888,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u78 Z290 78),Z3866,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u117 Z1064 117),Z5290,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1835,(R (R Z5846 u48 48) u127 127),Z1835,Z1835⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7168 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4296 u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1235,(R (R Z5401 u48 48) u90 90),Z1235,Z1235⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨(R Z3092 u64 64),(R Z7459 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z651,Z4464,Z651,Z651⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5531 u127 127),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u76 Z2281 76),(R Z6754 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3413,(R Z7621 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z878 20),(R Z5202 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1743,(R Z5697 u127 127),Z1743,Z1743⟩,⟨Z2581,Z6926,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z320 71),(R Z3947 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1102 u30 30),(R (R Z5320 u48 48) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1897 u53 53),Z5994,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2913 120),Z7240,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4344 u48 48),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1312 u28 28),Z5431,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2157,Z6386,Z2157,Z2157⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7513,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4510 u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1584,Z5564,Z1584,Z1584⟩,⟨Z2332,Z6793,Z2332,Z2332⟩,⟨Z3469,(R Z7676 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5227,Z943,Z943⟩,⟨Z1762,Z5741,Z1762,Z1762⟩,⟨Z2634,(R (R Z6999 u28 28) u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z337 7),Z4229,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5344 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1945,Z6078,Z1945,Z1945⟩,⟨(R u57 Z2948 57),Z7314,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4394 u48 48),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1384,Z5458,Z1384,Z1384⟩,⟨(R u107 Z2220 107),(R Z6538 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7550 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4566,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1635,(R Z5597 u127 127),Z1635,Z1635⟩,⟨(R u126 Z2386 126),Z6820,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3528,(R (R Z7725 u104 104) u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,(R Z7782 u104 104),(R u1 Z15 1)⟩,⟨(R u78 Z798 78),(R Z4666 u48 48),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u1 Z1672 1),(R Z5636 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z6865,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z5261 u48 48),Z1023,Z1023⟩,⟨Z1823,(R Z5821 u48 48),Z1823,Z1823⟩,⟨Z2680,(R Z7116 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z418 65),(R Z4273 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,(R (R Z5375 u48 48) u90 90),Z1184,Z1184⟩,⟨(R u71 Z2016 71),(R Z6194 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z7403,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4441 u48 48),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1472 u30 30),Z5509,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2267 u12 12) u43 43) u48 48),Z6722,(R (R (R Z2267 u12 12) u43 43) u48 48),(R (R (R Z2267 u12 12) u43 43) u48 48)⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7832 u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4708 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,Z5670,Z1720,Z1720⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨Z1077,(R Z5296 u48 48),Z1077,Z1077⟩,⟨Z1846,(R Z5862 u127 127),Z1846,Z1846⟩,⟨(R (R Z2795 u53 53) u56 56),Z7196,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R (R Z4310 u90 90) u127 127),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u57 Z1245 57),(R (R Z5407 u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),(R Z6330 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u116 116),(R Z7477 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z683 78),Z4484,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,Z5536,Z1553,Z1553⟩,⟨(R u76 Z2287 76),Z6760,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3422,Z7634,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,Z5209,Z897,Z897⟩,⟨Z1750,(R Z5710 u48 48),Z1750,Z1750⟩,⟨Z2586,Z6950,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z325 71),Z4195,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,(R Z5328 u90 90),Z1107,Z1107⟩,⟨(R u117 Z1903 117),Z6014,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z7255 u28 28) u116 116),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u107 Z535 107),Z4352,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1362 u28 28),(R Z5436 u48 48),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2162,(R Z6410 u28 28),Z2162,Z2162⟩,⟨(R u126 Z3205 126),Z7519,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4525 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1600,(R Z5570 u48 48),Z1600,Z1600⟩,⟨(R Z2344 u125 125),Z6799,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3475,(R Z7691 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R Z5234 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1777,(R Z5761 u48 48),Z1777,Z1777⟩,⟨Z2652,Z7024,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z341 7),Z4236,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5350 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,(R Z6094 u116 116),Z1968,Z1968⟩,⟨(R u121 Z2953 121),Z7325,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4402,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨(R u107 Z2224 107),(R Z6554 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3319,Z7561,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),Z4582,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,Z5602,Z1641,Z1641⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6833,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3563,(R (R Z7736 u28 28) u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7792 u116 116),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),Z4675,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1692 65),(R Z5642 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2503,(R Z6874 u104 104),Z2503,Z2503⟩⟩,⟨⟨(R Z268 u14 14),Z3854,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1046 u53 53),(R Z5270 u48 48),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1827,(R Z5827 u127 127),Z1827,Z1827⟩,⟨(R u117 Z2757 117),(R Z7131 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4286 u48 48) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R (R Z5381 u90 90) u127 127),Z1210,Z1210⟩,⟨(R u71 Z2022 71),Z6238,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z7417,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4445,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1487,(R Z5514 u48 48),Z1487,Z1487⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6729 u116 116),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3380,Z7599,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R (R Z7848 u104 104) u116 116),Z35⟩,⟨(R u65 Z856 65),(R Z5193 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5685,Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z6896 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3879,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1083,(R Z5302 u127 127),Z1083,Z1083⟩,⟨(R (R Z1865 u104 104) u116 116),Z5958,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7209,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z493,Z4316,Z493,Z493⟩,⟨(R u121 Z1274 121),Z5419,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6354,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3123 u116 116),Z7494,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4488 u48 48),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1562,(R Z5544 u48 48),Z1562,Z1562⟩,⟨Z2302,Z6770,Z2302,Z2302⟩,⟨Z3428,(R Z7646 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3727,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),(R Z5215 u48 48),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1754,(R Z5725 u48 48),Z1754,Z1754⟩,⟨(R Z2611 u118 118),Z6973,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z329 71),Z4204,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u118 118),(R (R Z5333 u48 48) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1914 117),Z6034,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2940 57),(R Z7278 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4370,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1366 u28 28),Z5443,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2183,(R Z6442 u116 116),Z2183,Z2183⟩,⟨Z3231,(R Z7525 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),Z4532,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1604 u127 127),(R Z5576 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2348,(R Z6808 u28 28),Z2348,Z2348⟩,⟨Z3505,(R Z7707 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z971 20),(R Z5240 u48 48),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1791 u43 43),(R Z5768 u48 48),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,Z7031,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z361 71),(R Z4252 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R Z5356 u48 48) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1975 u118 118),Z6114,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2961 121),Z7347,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4414,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1393,Z5486,Z1393,Z1393⟩,⟨(R u107 Z2233 107),Z6586,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3326,Z7572,Z3326,Z3326⟩⟩,⟨⟨Z758,(R Z4624 u48 48),Z758,Z758⟩,⟨Z1649,(R Z5610 u48 48),Z1649,Z1649⟩,⟨Z2417,(R Z6841 u28 28),Z2417,Z2417⟩,⟨Z3569,(R (R Z7749 u28 28) u104 104),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7756 u28 28),(R u1 Z4 1)⟩,⟨(R u78 (R u76 Z785 76) 78),(R Z4647 u127 127),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1655,(R Z5625 u48 48),Z1655,Z1655⟩,⟨Z2431,Z6850,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z980 20),Z5248,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u107 Z1808 107),Z5777,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,(R Z7066 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z368 71),(R Z4260 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5365 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R Z6150 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7381 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4420 u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5493 u48 48) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2238 107),(R Z6634 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3341,(R Z7586 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7813 u116 116),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R Z4692 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5656 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u78 Z287 78),Z3862,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u117 Z1056 117),(R Z5285 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1832,(R Z5841 u48 48),Z1832,Z1832⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7158 u104 104),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z450,(R Z4292 u90 90),Z450,Z450⟩,⟨(R u120 Z1224 120),(R (R Z5396 u90 90) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6270,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z3059 121),(R Z7447 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z638,Z4452,Z638,Z638⟩,⟨(R Z1499 u125 125),(R Z5525 u48 48),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6744,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3388,(R Z7616 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,(R Z5198 u90 90),Z873,Z873⟩,⟨Z1739,(R (R Z5692 u48 48) u127 127),Z1739,Z1739⟩,⟨Z2573,Z6911,Z2573,Z2573⟩⟩,⟨⟨(R u7 Z317 7),Z3886,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1098 u30 30),(R Z5316 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1873,Z5978,Z1873,Z1873⟩,⟨(R u120 Z2858 120),Z7230,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z519 u43 43),Z4339,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1282 u90 90),Z5425,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2147,Z6374,Z2147,Z2147⟩,⟨(R u62 Z3182 62),Z7503,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u78 Z700 78),Z4506,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1580,(R Z5559 u48 48),Z1580,Z1580⟩,⟨Z2321,Z6787,Z2321,Z2321⟩,⟨Z3446,(R Z7671 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z87,Z87⟩,⟨(R u20 Z922 20),Z5223,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1759,(R Z5733 u48 48),Z1759,Z1759⟩,⟨Z2620,(R Z6992 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z334,Z4223,Z334,Z334⟩,⟨Z1129,(R Z5340 u90 90),Z1129,Z1129⟩,⟨Z1931,Z6054,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z7301,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4383,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1376,Z5452,Z1376,Z1376⟩,⟨(R u107 Z2216 107),Z6518,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7533,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4559,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5591 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z6814,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,Z7720,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R (R Z7764 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R u78 (R u76 Z795 76) 78),(R Z4652 u48 48),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1659,(R Z5631 u127 127),Z1659,Z1659⟩,⟨(R Z2451 u127 127),Z6859,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z989 20),(R Z5257 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1820,(R Z5788 u127 127),Z1820,Z1820⟩,⟨Z2674,(R Z7097 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z392 1),(R Z4269 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5371 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z6174,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7393 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z615,Z4431,Z615,Z615⟩,⟨(R Z1469 u30 30),Z5501,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2242,(R Z6694 u116 116),Z2242,Z2242⟩,⟨Z3355,(R Z7591 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z7827,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z4704,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5665 u48 48),Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z6889,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u78 Z291 78),Z3868,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u117 Z1067 117),(R Z5291 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1836,(R (R Z5852 u48 48) u127 127),Z1836,Z1836⟩,⟨(R u62 Z2789 62),Z7179,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4306 u90 90),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z5402 u48 48) u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7469 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4467 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1541 126),Z5532,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2282,Z6757,Z2282,Z2282⟩,⟨Z3415,Z7622,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z879 20),(R Z5206 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1744,Z5700,Z1744,Z1744⟩,⟨Z2582,Z6928,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z321 71),Z3966,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R Z5321 u90 90),Z1103,Z1103⟩,⟨Z1899,Z5998,Z1899,Z1899⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z7242,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u76 Z525 76),Z4347,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5432,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2159,Z6390,Z2159,Z2159⟩,⟨(R u126 Z3200 126),Z7515,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4512 u127 127),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1585,(R Z5565 u127 127),Z1585,Z1585⟩,⟨Z2336,Z6795,Z2336,Z2336⟩,⟨Z3470,Z7677,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R Z5228 u48 48),Z958,Z958⟩,⟨Z1763,(R Z5742 u127 127),Z1763,Z1763⟩,⟨Z2635,Z7003,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z338 7),Z4231,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R (R Z5345 u48 48) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1949,(R Z6082 u104 104),Z1949,Z1949⟩,⟨(R u121 Z2949 121),Z7320,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4396 u48 48),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1385,Z5462,Z1385,Z1385⟩,⟨(R u107 Z2221 107),(R Z6542 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7555 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4567,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z5598,Z1637,Z1637⟩,⟨(R u126 Z2388 126),Z6823,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3530,(R Z7728 u116 116),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R Z7785 u116 116),(R u1 Z16 1)⟩,⟨(R u78 Z799 78),(R Z4667 u48 48),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1674 1),(R (R Z5637 u48 48) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2490,(R Z6867 u116 116),Z2490,Z2490⟩⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z1025,Z5262,Z1025,Z1025⟩,⟨Z1824,(R (R Z5822 u48 48) u127 127),Z1824,Z1824⟩,⟨(R u20 Z2681 20),Z7120,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4275 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1193 20),(R Z5376 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2018 71),Z6218,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z7405,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4442 u48 48),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1481,Z5510,Z1481,Z1481⟩,⟨(R u107 Z2269 107),Z6725,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3375,(R (R Z7595 u28 28) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z7835 u104 104) u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4730 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R Z5671 u127 127),Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3876,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R (R Z5297 u48 48) u127 127),Z1079,Z1079⟩,⟨Z1848,(R Z5868 u127 127),Z1848,Z1848⟩,⟨Z2825,Z7204,Z2825,Z2825⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R (R Z4311 u90 90) u127 127),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R u57 Z1248 57),(R Z5410 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6334,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u116 116),(R (R Z7481 u104 104) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4485 u48 48),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1554,Z5540,Z1554,Z1554⟩,⟨(R u76 Z2288 76),(R Z6762 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3424,Z7637,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,Z5210,Z909,Z909⟩,⟨Z1751,Z5711,Z1751,Z1751⟩,⟨Z2596,Z6955,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),Z4199,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5329 u90 90),Z1108,Z1108⟩,⟨(R u117 Z1905 117),Z6018,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z7259,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u107 Z538 107),Z4362,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1363 u28 28),Z5437,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2173,Z6418,Z2173,Z2173⟩,⟨(R u126 Z3206 126),(R Z7520 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4527 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1601 u127 127),(R (R Z5571 u48 48) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2345 u125 125),(R Z6804 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3500,(R Z7693 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),Z5236,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1787 u43 43),Z5762,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2655,(R Z7025 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z342 7),Z4245,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5352 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6102,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2955 121),Z7326,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4403,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1390,(R Z5472 u127 127),Z1390,Z1390⟩,⟨(R u107 Z2226 107),(R Z6558 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,(R Z7562 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),Z4583,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1642,Z5606,Z1642,Z1642⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6837 u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3564,(R (R Z7739 u28 28) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z7799,(R u65 Z20 65)⟩,⟨Z804,Z4676,Z804,Z804⟩,⟨(R u65 Z1694 65),Z5645,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u104 104),(R (R Z6876 u104 104) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R Z269 u14 14),Z3858,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1047 u53 53),Z5271,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1828,Z5830,Z1828,Z1828⟩,⟨(R u117 Z2758 117),Z7139,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4287 u48 48) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),(R (R Z5390 u48 48) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2023 71),Z6242,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z7426,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4447,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1495 u125 125),Z5515,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2273 107),Z6735,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3382,Z7602,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R Z7851 u116 116),(R u1 Z36 1)⟩,⟨Z859,(R Z5194 u90 90),Z859,Z859⟩,⟨Z1732,(R Z5686 u127 127),Z1732,Z1732⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6897,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3880,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1086,Z5305,Z1086,Z1086⟩,⟨(R Z1866 u104 104),Z5962,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7211,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z514 u12 12),Z4318,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z5420,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6362 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7495,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u78 Z692 78),Z4490,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1563,Z5545,Z1563,Z1563⟩,⟨Z2308,Z6773,Z2308,Z2308⟩,⟨Z3430,(R (R Z7650 u28 28) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5216,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1755,Z5726,Z1755,Z1755⟩,⟨(R (R Z2612 u116 116) u118 118),Z6978,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z330 71),Z4206,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),(R Z5334 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1919,Z6038,Z1919,Z1919⟩,⟨(R u57 Z2941 57),(R Z7281 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4371,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1369,Z5444,Z1369,Z1369⟩,⟨Z2185,(R Z6454 u28 28),Z2185,Z2185⟩,⟨(R Z3232 u64 64),(R (R Z7526 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4535,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),Z5579,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2354 62),Z6809,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3512,Z7709,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3782,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u20 Z973 20),Z5241,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u107 Z1793 107),(R Z5769 u48 48),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2659,(R Z7032 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z362 71),(R Z4254 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5357 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6118,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),(R Z7356 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4415,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1426 76),(R Z5487 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2234 107),(R Z6594 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3327,Z7575,Z3327,Z3327⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4627,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1650,Z5611,Z1650,Z1650⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z6842 u28 28),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,⟨Z3570,(R (R Z7752 u28 28) u116 116),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R (R Z7757 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u78 Z787 78),(R Z4648 u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1656,Z5626,Z1656,Z1656⟩,⟨(R u107 Z2434 107),Z6852,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3792,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z982 20),(R Z5251 u48 48),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1814,(R Z5778 u127 127),Z1814,Z1814⟩,⟨Z2668,Z7076,Z2668,Z2668⟩⟩,⟨⟨(R Z386 u104 104),(R Z4262 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1171 71),(R (R Z5366 u48 48) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z6154,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7383 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z597 76),Z4421,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1447,Z5494,Z1447,Z1447⟩,⟨(R u107 Z2239 107),(R Z6646 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,(R Z7588 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7821 u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4701,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5657,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z6886,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u78 Z288 78),Z3863,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u117 Z1058 117),Z5286,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1833,(R (R Z5842 u48 48) u127 127),Z1833,Z1833⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7161 u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z460,(R Z4294 u90 90),Z460,Z460⟩,⟨(R u120 Z1228 120),(R (R Z5397 u48 48) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6271,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7451 u28 28) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z641,Z4462,Z641,Z641⟩,⟨(R u126 Z1530 126),Z5526,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6745,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3390,(R Z7618 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z875 20),(R Z5200 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1740,Z5693,Z1740,Z1740⟩,⟨Z2576,(R Z6915 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z318 71),Z3927,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1100 u30 30),(R Z5317 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1876,Z5982,Z1876,Z1876⟩,⟨(R u117 Z2863 117),Z7232,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z520 76),Z4340,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5426,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2149,Z6378,Z2149,Z2149⟩,⟨(R u62 Z3188 62),Z7508,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u78 Z701 78),Z4507,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1581,Z5560,Z1581,Z1581⟩,⟨Z2323,(R Z6788 u104 104),Z2323,Z2323⟩,⟨Z3447,(R Z7673 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨(R u20 Z926 20),Z5224,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1760,(R Z5736 u48 48),Z1760,Z1760⟩,⟨Z2623,(R Z6995 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z335 7),(R Z4226 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5341 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1934,(R Z6062 u28 28),Z1934,Z1934⟩,⟨(R u57 Z2946 57),(R Z7310 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4391,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1379,(R Z5453 u127 127),Z1379,Z1379⟩,⟨(R u107 Z2217 107),(R Z6526 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3302 126),(R Z7541 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4562 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5592,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),(R Z6816 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,(R Z7721 u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,Z7772,(R u1 Z13 1)⟩,⟨(R u78 (R u76 Z796 76) 78),(R Z4654 u48 48),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R u1 Z1663 1),(R Z5632 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,(R Z6861 u116 116),Z2481,Z2481⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3825,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),Z5258,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1821,(R Z5817 u48 48),Z1821,Z1821⟩,⟨(R u20 Z2675 20),Z7101,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4271 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R (R Z5372 u90 90) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z6178,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7400,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z618,Z4432,Z618,Z618⟩,⟨(R Z1470 u30 30),(R Z5502 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2256,Z6713,Z2256,Z2256⟩,⟨Z3359,(R (R Z7592 u28 28) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7828 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4706 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1714,Z5666,Z1714,Z1714⟩,⟨(R u121 Z2535 121),Z6890,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,⟨Z1070,(R Z5292 u48 48),Z1070,Z1070⟩,⟨Z1837,Z5855,Z1837,Z1837⟩,⟨(R u62 Z2790 62),Z7182,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4307 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1242 57),(R Z5403 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),(R Z6310 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7472 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4474,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5534,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u76 Z2283 76),Z6758,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3417,(R (R Z7625 u104 104) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,(R (R Z5207 u90 90) u127 127),Z882,Z882⟩,⟨Z1746,(R Z5701 u127 127),Z1746,Z1746⟩,⟨Z2584,Z6940,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z322 71),(R Z4191 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1104,(R Z5325 u90 90),Z1104,Z1104⟩,⟨(R u117 Z1900 117),Z6002,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7246 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4350,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1341,Z5433,Z1341,Z1341⟩,⟨Z2160,(R Z6394 u116 116),Z2160,Z2160⟩,⟨(R u126 Z3202 126),(R Z7517 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z705,Z4515,Z705,Z705⟩,⟨Z1590,(R Z5566 u48 48),Z1590,Z1590⟩,⟨Z2339,(R Z6796 u28 28),Z2339,Z2339⟩,⟨Z3471,(R (R Z7680 u104 104) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,Z5229,Z961,Z961⟩,⟨Z1764,Z5745,Z1764,Z1764⟩,⟨Z2637,Z7005,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z339 7),Z4232,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5346 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,Z6086,Z1955,Z1955⟩,⟨(R u121 Z2951 121),(R Z7322 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4399,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1386,(R Z5466 u48 48),Z1386,Z1386⟩,⟨(R u107 Z2222 107),(R Z6546 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3306 126),(R Z7557 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4568,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z5600,Z1638,Z1638⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6825,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3531,(R Z7734 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7786,(R u1 Z17 1)⟩,⟨(R u78 Z800 78),(R (R Z4670 u48 48) u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1680,Z5638,Z1680,Z1680⟩,⟨(R Z2501 u104 104),(R Z6869 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨Z263,Z3837,Z263,Z263⟩,⟨Z1028,Z5266,Z1028,Z1028⟩,⟨Z1825,Z5823,Z1825,Z1825⟩,⟨(R u20 Z2682 20),Z7122,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4283 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1196,(R Z5377 u90 90),Z1196,Z1196⟩,⟨(R u71 Z2019 71),(R Z6226 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7407,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z625,(R Z4443 u48 48),Z625,Z625⟩,⟨Z1484,Z5511,Z1484,Z1484⟩,⟨(R u107 Z2270 107),(R Z6726 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3376,(R Z7596 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R Z7838 u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z4731 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R Z5680 u48 48),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6894,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3877,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1080,Z5298,Z1080,Z1080⟩,⟨Z1853,Z5923,Z1853,Z1853⟩,⟨Z2842,(R Z7205 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u76 Z481 76),Z4314,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1253 57),(R (R Z5411 u90 90) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2119 121),(R Z6342 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3120,Z7490,Z3120,Z3120⟩⟩,⟨⟨(R u78 Z686 78),(R Z4486 u48 48),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1557,(R Z5541 u127 127),Z1557,Z1557⟩,⟨Z2295,Z6766,Z2295,Z2295⟩,⟨Z3425,Z7639,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5211,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1752,Z5715,Z1752,Z1752⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6961 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z327 71),Z4200,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1113,(R Z5330 u90 90),Z1113,Z1113⟩,⟨(R u117 Z1909 117),(R Z6022 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2938 57),Z7262,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4364,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1364 u28 28),Z5441,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2177,Z6426,Z2177,Z2177⟩,⟨(R u126 Z3209 126),(R Z7522 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4528 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1602 u127 127),Z5572,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2346 u125 125),Z6806,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3501,(R (R Z7695 u28 28) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),Z5237,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1788,Z5766,Z1788,Z1788⟩,⟨Z2656,(R Z7027 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z343 7),Z4247,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5353 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6106,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z7329,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4404,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1391,(R Z5481 u48 48),Z1391,Z1391⟩,⟨(R u107 Z2230 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),Z4584,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,(R Z5607 u127 127),Z1643,Z1643⟩,⟨Z2401,(R Z6839 u28 28),Z2401,Z2401⟩,⟨Z3566,(R Z7741 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7801 u116 116),(R u65 Z21 65)⟩,⟨Z811,Z4687,Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z5646 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u104 104),Z6878,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨(R Z1049 u53 53),Z5272,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1829,(R Z5831 u127 127),Z1829,Z1829⟩,⟨(R u117 Z2761 117),(R Z7143 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4288 u48 48) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1217 120),(R Z5391 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2031,Z6246,Z2031,Z2031⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7428,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4448,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1496 u125 125),Z5519,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2274 107),Z6741,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3384,(R Z7607 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5195 u90 90),Z864,Z864⟩,⟨Z1734,(R Z5687 u48 48),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6898,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3881,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5312 u127 127),Z1088,Z1088⟩,⟨(R (R Z1869 u104 104) u116 116),Z5966,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7213 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4319,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1277 121),Z5421,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z6363 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7499 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z693 78),Z4492,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1564,Z5546,Z1564,Z1564⟩,⟨Z2310,Z6780,Z2310,Z2310⟩,⟨Z3441,Z7654,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),Z5220,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1756,Z5730,Z1756,Z1756⟩,⟨Z2613,(R Z6980 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z4211,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1126 u118 118),(R Z5335 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨(R u57 Z2942 57),(R (R Z7285 u104 104) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4372,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1372,Z5446,Z1372,Z1372⟩,⟨Z2186,Z6478,Z2186,Z2186⟩,⟨(R Z3233 u64 64),(R Z7528 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4547,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z5586 u127 127),Z1606,Z1606⟩,⟨(R u62 Z2356 62),Z6811,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3517,(R Z7713 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3783,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z974 20),Z5245,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u107 Z1796 107),(R Z5772 u48 48),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2660 u116 116),Z7047,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4255 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5361 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R (R Z7360 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4416,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1427,(R Z5488 u48 48),Z1427,Z1427⟩,⟨(R u107 Z2235 107),(R Z6610 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3333,(R Z7578 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),Z4631,(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1652,Z5612,Z1652,Z1652⟩,⟨(R (R Z2426 u43 43) u48 48),(R (R Z6843 u28 28) u104 104),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3572,(R Z7753 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R (R Z7759 u28 28) u104 104),(R u1 Z6 1)⟩,⟨(R u78 Z788 78),(R Z4649 u48 48),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1657,Z5627,Z1657,Z1657⟩,⟨(R u107 Z2438 107),Z6856,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3817,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z983 20),Z5252,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨Z2669,Z7084,Z2669,Z2669⟩⟩,⟨⟨Z387,(R Z4263 u90 90),Z387,Z387⟩,⟨(R u71 Z1172 71),(R Z5367 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),(R Z6162 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7385,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z598 76),Z4422,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1461,Z5497,Z1461,Z1461⟩,⟨(R u107 Z2240 107),(R Z6674 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3352,(R Z7589 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7823 u104 104),(R u65 Z26 65)⟩,⟨(R u1 Z828 1),Z4702,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),Z5661,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),Z6887,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u117 Z1062 117),Z5287,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1834,(R Z5845 u48 48),Z1834,Z1834⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7165 u104 104) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4295 u90 90),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R Z1229 u84 84),(R (R Z5398 u48 48) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6278,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3071,Z7455,Z3071,Z3071⟩⟩,⟨⟨Z644,Z4463,Z644,Z644⟩,⟨(R u126 Z1535 126),Z5530,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2279,(R Z6746 u116 116),Z2279,Z2279⟩,⟨Z3412,Z7620,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z877 20),(R (R Z5201 u48 48) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1741,Z5696,Z1741,Z1741⟩,⟨Z2579,Z6919,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z319 71),Z3931,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1101 u30 30),(R Z5319 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1894 u53 53),(R Z5990 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2864 117),(R Z7236 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4342 u48 48),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5429,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2151,(R Z6382 u104 104),Z2151,Z2151⟩,⟨(R u62 Z3191 62),(R Z7512 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u78 Z702 78),Z4508,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1582,Z5561,Z1582,Z1582⟩,⟨Z2330,(R Z6791 u116 116),Z2330,Z2330⟩,⟨Z3449,Z7675,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z930,Z5225,Z930,Z930⟩,⟨Z1761,(R (R Z5737 u48 48) u127 127),Z1761,Z1761⟩,⟨Z2632,(R Z6997 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),(R Z4228 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5342 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z6070,Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z7312,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4392,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1381,(R Z5457 u48 48),Z1381,Z1381⟩,⟨(R u107 Z2219 107),(R Z6534 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3303 126),Z7543,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4564 u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1634,Z5596,Z1634,Z1634⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6819 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3527,Z7722,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3608,(R Z7780 u116 116),(R u1 Z14 1)⟩,⟨(R u78 (R u76 Z797 76) 78),(R Z4655 u48 48),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R u1 Z1666 1),(R Z5633 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2486,(R Z6864 u104 104),Z2486,Z2486⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z5260,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1822,(R Z5818 u48 48),Z1822,Z1822⟩,⟨(R u20 Z2676 20),Z7110,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4272 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1183 20),(R Z5374 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1997 7),Z6182,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z7401 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4440,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5508 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2264 u12 12) u43 43) u48 48),(R Z6721 u28 28),(R (R (R Z2264 u12 12) u43 43) u48 48),(R (R (R Z2264 u12 12) u43 43) u48 48)⟩,⟨Z3372,(R Z7593 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7830 u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4707 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1717,Z5667,Z1717,Z1717⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6891 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z293 78),Z3874,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1076,(R Z5293 u48 48),Z1076,Z1076⟩,⟨Z1838,(R Z5856 u127 127),Z1838,Z1838⟩,⟨(R u62 Z2792 62),Z7185,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4308 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1244 57),(R Z5406 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6314,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7474 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4482,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5535 u48 48),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u76 Z2286 76),(R Z6759 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3420,(R Z7628 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,Z5208,Z884,Z884⟩,⟨Z1749,(R Z5707 u127 127),Z1749,Z1749⟩,⟨Z2585,(R Z6949 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z324 71),(R Z4192 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R (R Z5326 u90 90) u127 127),Z1105,Z1105⟩,⟨Z1902,(R Z6010 u104 104),Z1902,Z1902⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z7251 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4351,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1358,Z5435,Z1358,Z1358⟩,⟨Z2161,Z6398,Z2161,Z2161⟩,⟨(R u126 Z3203 126),Z7518,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4523,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,(R Z5567 u48 48),Z1591,Z1591⟩,⟨(R Z2342 u125 125),Z6797,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,(R Z7683 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),Z5233,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,(R Z5752 u127 127),Z1765,Z1765⟩,⟨Z2651,(R Z7020 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z340 7),Z4235,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5347 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z6090,Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z7323,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4400,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1388,Z5467,Z1388,Z1388⟩,⟨(R u107 Z2223 107),(R (R Z6550 u28 28) u104 104),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3318,(R (R Z7559 u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),Z4571,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,(R Z5601 u48 48),Z1640,Z1640⟩,⟨(R u126 Z2391 126),(R Z6829 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,(R Z7735 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R (R Z7789 u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u76 Z802 76),(R (R Z4671 u48 48) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1689 65),Z5641,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2502 u104 104),(R Z6872 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z266,Z3840,Z266,Z266⟩,⟨Z1044,(R Z5267 u127 127),Z1044,Z1044⟩,⟨Z1826,Z5826,Z1826,Z1826⟩,⟨(R u20 Z2686 20),(R Z7126 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4285 u48 48) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1199 20),(R Z5380 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2021 71),Z6234,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z7413 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4444 u48 48),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1485,Z5513,Z1485,Z1485⟩,⟨(R u107 Z2271 107),Z6727,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3378,Z7598,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R (R Z7844 u104 104) u116 116),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z4732 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z5681,Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6895,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3878,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨Z2843,Z7207,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z484 78),Z4315,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u57 Z1254 57),(R (R Z5417 u90 90) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6350,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3121 u116 116),(R Z7491 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4487 u48 48),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1560,Z5543,Z1560,Z1560⟩,⟨Z2299,(R Z6769 u28 28),Z2299,Z2299⟩,⟨Z3427,(R Z7643 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5212,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1753,(R Z5716 u127 127),Z1753,Z1753⟩,⟨(R (R Z2608 u116 116) u118 118),Z6965,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z328 71),Z4203,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R Z5332 u90 90),Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z6030,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2939 57),(R Z7276 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4366 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1365 u28 28),(R Z5442 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7523 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4531,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1603 u127 127),Z5575,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2347 u125 125),Z6807,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,Z7699,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨Z969,Z5239,Z969,Z969⟩,⟨(R Z1790 u43 43),(R Z5767 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,(R (R Z7029 u104 104) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z344 7),Z4248,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5355 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6110,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2957 121),Z7337,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4413,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1392,Z5482,Z1392,Z1392⟩,⟨(R u107 Z2232 107),Z6578,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3323,Z7569,Z3323,Z3323⟩⟩,⟨⟨Z754,(R Z4587 u127 127),Z754,Z754⟩,⟨Z1646,Z5609,Z1646,Z1646⟩,⟨Z2415,(R Z6840 u28 28),Z2415,Z2415⟩,⟨Z3568,(R (R Z7746 u28 28) u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7803 u104 104),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4688,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5652 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u104 104),(R Z6879 u116 116),(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R Z271 u14 14),Z3860,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u117 Z1053 117),Z5275,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1830,(R Z5837 u127 127),Z1830,Z1830⟩,⟨(R u117 Z2764 117),(R Z7153 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z436,(R Z4289 u90 90),Z436,Z436⟩,⟨Z1222,(R Z5392 u90 90),Z1222,Z1222⟩,⟨(R Z2052 u48 48),(R Z6254 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3048 121),Z7436,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4450,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1497 u125 125),Z5521,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6742,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3385,(R Z7613 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z866 20),(R Z5196 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1735,(R Z5688 u48 48),Z1735,Z1735⟩,⟨Z2560,(R Z6899 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z315 7),Z3882,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1089,(R Z5313 u90 90),Z1089,Z1089⟩,⟨(R (R Z1870 u104 104) u116 116),Z5970,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7217 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4322,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u121 Z1279 121),Z5423,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6366,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7501,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z695 78),Z4494,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1566,Z5549,Z1566,Z1566⟩,⟨Z2318,(R Z6783 u28 28),Z2318,Z2318⟩,⟨Z3443,(R Z7662 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5221 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1757,(R Z5731 u127 127),Z1757,Z1757⟩,⟨Z2617,Z6983,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z332 71),Z4215,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),(R Z5338 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u57 Z2943 57),(R Z7288 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4374,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1373,(R Z5447 u48 48),Z1373,Z1373⟩,⟨Z2187,(R Z6486 u116 116),Z2187,Z2187⟩,⟨(R Z3234 u64 64),(R (R Z7529 u28 28) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4548,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z5587,Z1614,Z1614⟩,⟨(R u62 Z2365 62),Z6812,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,(R Z7716 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3784,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z976 20),(R Z5246 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1797,(R (R Z5773 u48 48) u127 127),Z1797,Z1797⟩,⟨(R Z2661 u116 116),(R Z7051 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4258 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R (R Z5362 u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7364,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4418 u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),(R Z5489 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2236 107),Z6614,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3337,Z7581,Z3337,Z3337⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4643,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1653,Z5615,Z1653,Z1653⟩,⟨(R u107 Z2428 107),(R Z6845 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3574,(R (R Z7754 u28 28) u104 104),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34724 ok34724)
