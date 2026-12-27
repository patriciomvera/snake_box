import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s37962 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 90117) (lf 90117)) (node (lf 53328528777233) (lf 1026940568519524359) (lf 53328528777233) (lf 53328528777233)) (node (lf 14430101705) (lf 8265042165009354391606) (lf 14430101705) (lf 14430101705)) (node (lf 12986944727638820388896) (lf 7453250294686092181516) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 3020136461) (lf 3359063) (lf 3020136461) (lf 3020136461)) (node (lf 26940786663433) (lf 7822284264148849655836) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 1035951066443415610) (lf 7449747535) (lf 7449747535)) (node (lf 135805726941351) (lf 8781623039076013375510) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 100064886702087) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 126450682773544) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217476) (lf 9150593983432754987092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192107241) (lf 828759099599880230) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878685320429704) (lf 105562444922938) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11584825526706189451290) (lf 1116987273641410604) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287405265141786) (lf 8191029983444245594120) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 141303956185305))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 1117018061242564708) (lf 15101075617) (lf 15101075617)) (node (lf 1477229061658452036) (lf 8265123229802647207990) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 9445746396616225063072) (lf 8191264172823892541452) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 8043735284817523802176) (lf 6510223433) (lf 6510223433)) (node (lf 1080992019110461640) (lf 7674638252865355120666) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537312389) (lf 3892641803) (lf 10537312389) (lf 10537312389)) (node (lf 1080969475564880044) (lf 1080973869248479272) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16577667287) (lf 9150611998930776129622) (lf 16577667287) (lf 16577667287)) (node (lf 8892402629997261095088) (lf 127555698245674) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18143888236565) (lf 131948912001035) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362477601) (lf 8043735273822407524396) (lf 4362477601) (lf 4362477601)) (node (lf 6241869909) (lf 127555697967112) (lf 6241869909) (lf 6241869909)) (lf 17181802716))) (node (node (node (lf 13221568645) (lf 3522861) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 963875879145439290) (lf 128106595131529) (lf 128106595131529)) (node (lf 13134604257418382426180) (lf 828747003763834900) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 2214731789) (lf 3309935) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 9150593952646429409308) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 9150566950839874437184) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941613) (lf 828753601639006240) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279781031942) (lf 900814488306286603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12349489300) (lf 1035947767908483112) (lf 12349489300) (lf 12349489300)) (node (lf 66526963769429) (lf 8855473108646722584676) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 936856486981271620) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 1008911876090232843) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663171) (lf 9150566939844758159404) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (lf 3260675))) (node (node (node (lf 9740205152083120300038) (lf 3457353) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 56628540153895) (lf 8043600157037493141532) (lf 56628540153895) (lf 56628540153895)) (node (lf 5033730061) (lf 981901273039798330) (lf 5033730061) (lf 5033730061)) (node (lf 1612353545167495266) (lf 7969930269934786052116) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 11879587985) (lf 3506553) (lf 11879587985) (lf 11879587985)) (node (lf 385067) (lf 1080958476085461032) (lf 385067) (lf 385067)) (node (lf 14430134467) (lf 9150593976835685220424) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 1071984265401319456) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563860617) (lf 954863185889493046) (lf 14563860617) (lf 14563860617)) (node (lf 1107986675685277846) (lf 7822239236948668891180) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 136904298930389) (lf 999887086058979360) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986667575) (lf 1044949475913236548) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612447) (lf 1008922871206674443) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 1026920777309962294) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926708973774) (lf 8191048000041778364428) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162383)))) (node (node (node (node (lf 155659) (lf 3293467) (lf 155659) (lf 155659)) (node (lf 87046201075363972919820304) (lf 1117012562409111559) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503909059) (lf 8043735279319965663286) (lf 15503909059) (lf 15503909059)) (node (lf 141302345490641) (lf 7969786150348663422988) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 6346382602072256233604) (lf 3178841) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1333091880732508168) (lf 8412580074508629049372) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14027448523) (lf 1080989262411497530) (lf 14027448523) (lf 14027448523)) (node (lf 132506789404901) (lf 828750302701420570) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1220629) (lf 85771235573788) (lf 1220629) (lf 1220629)) (node (lf 62125695639569) (lf 954868679756480552) (lf 62125695639569) (lf 62125695639569)) (node (lf 990910679573102740) (lf 8855473099850629562452) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192074417) (lf 909828290939273254) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85231410240267290920763402) (lf 116557561364538) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575917) (lf 8043645201829859950636) (lf 4362575917) (lf 4362575917)) (node (lf 121510733373595) (lf 8191047997842755108872) (lf 121510733373595) (lf 121510733373595)) (lf 1153058410315186360))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 1117019160754192486) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 9150566945342316298294) (lf 14564270277) (lf 14564270277)) (node (lf 6778806307) (lf 8191291194421656813580) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (node (lf 59926403964965) (lf 8043744272225569259548) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965201) (lf 8855392024062220468288) (lf 7583965201) (lf 7583965201)) (node (lf 16040960227) (lf 936849887898239002) (lf 16040960227) (lf 16040960227))) (node (node (lf 14295408773) (lf 125351036780555) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564863632) (lf 1008922871206674472) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577716439) (lf 8486511200076538052698) (lf 16577716439) (lf 16577716439)) (node (lf 958563) (lf 882806693846089776) (lf 958563) (lf 958563))) (node (node (lf 33537051025429) (lf 900825483422728199) (lf 33537051025429) (lf 33537051025429)) (node (lf 141300197630113) (lf 8855392013067104190508) (lf 141300197630113) (lf 141300197630113)) (node (lf 794717) (lf 1044953869933281288) (lf 794717) (lf 794717)) (lf 17249018081))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 7822194192156302082076) (lf 11611185315) (lf 11611185315)) (node (lf 8560262142083443753096) (lf 1035933474257109050) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474425509) (lf 6051252713483388846100) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 3288473609) (lf 3441009) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 9150620974244193681436) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 9150620994035402981440) (lf 5839167571) (lf 5839167571)) (node (lf 893029) (lf 7969786161343779700768) (lf 893029) (lf 893029))) (node (node (lf 14429708439) (lf 1008900880973791243) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 1035951066443415592) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498056) (lf 999873891919446024) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 958565) (lf 972888582535184458) (lf 958565) (lf 958565))) (node (node (lf 88521223348365) (lf 1116998268757737483) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 9150593961442522431532) (lf 15235375299) (lf 15235375299)) (node (lf 6510338127) (lf 5682272791614206427148) (lf 6510338127) (lf 6510338127)) (lf 3514795))) (node (node (node (lf 109960827576452) (lf 3440973) (lf 109960827576452) (lf 109960827576452)) (node (lf 88859811120685952419553286) (lf 9150404801462079504412) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6241787917) (lf 1080980466318344250) (lf 6241787917) (lf 6241787917)) (node (lf 131407277777123) (lf 1044919786011836438) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 909359) (lf 981884780365135912) (lf 909359) (lf 909359)) (node (lf 8043744303020015894674) (lf 8412679184486756958292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194319) (lf 1044926384021225508) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563942549) (lf 1008906378532012043) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 8412535047308448284716) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 936845487368699952) (lf 16711885013) (lf 16711885013)) (node (lf 16577781975) (lf 1044953874765119568) (lf 16577781975) (lf 16577781975))) (node (node (lf 253975) (lf 1035944469373550603) (lf 253975) (lf 253975)) (node (lf 117111478853765) (lf 7379562420672666271798) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008928926440472734) (lf 828750301761896460) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293455)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1080987063388209163) (lf 15100813471) (lf 15100813471)) (node (lf 126458200129730) (lf 8855392018564662329398) (lf 126458200129730) (lf 126458200129730)) (node (lf 141302345441489) (lf 909828289194442764) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 774704907278172292) (lf 3391835) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90067113590792198824411146) (lf 7822320292945868685340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 7822320312737077985344) (lf 1695947) (lf 1695947)) (node (lf 132506789404873) (lf 828755800259641370) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182981046450943836164) (lf 1008892087766876188) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751783085) (lf 1026926274868150312) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 8486484176279750525014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 127555698212902) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120407060603027) (lf 119856096297018) (lf 120407060603027) (lf 120407060603027)) (node (lf 532539) (lf 8855301941074556616748) (lf 532539) (lf 532539)) (node (lf 120410684874907) (lf 828753600028393480) (lf 120410684874907) (lf 120410684874907)) (lf 958525))) (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 819740897712603164) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 9150593966940080570422) (lf 15638077641) (lf 15638077641)) (node (lf 15369789635) (lf 8781623033578455236620) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433739) (lf 3424613) (lf 1433739) (lf 1433739)) (node (lf 90671650296583557193433100) (lf 8855401011470265925660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132506252353743) (lf 8412679173491640680512) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040878251) (lf 7453367395972985421850) (lf 16040878251) (lf 16040878251))) (node (node (lf 14295474325) (lf 131950724382760) (lf 14295474325) (lf 14295474325)) (node (lf 1466531) (lf 981902372551442472) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 8855464095949909688410) (lf 1777753) (lf 1777753)) (node (lf 811091) (lf 127555698294832) (lf 811091) (lf 811091))) (node (node (lf 33537319477261) (lf 954868679756480523) (lf 33537319477261) (lf 33537319477261)) (node (lf 140750441808032) (lf 8412679162496524402732) (lf 140750441808032) (lf 140750441808032)) (node (lf 761885) (lf 6051198665889813790732) (lf 761885) (lf 761885)) (lf 17248821441))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 8486276978811053899804) (lf 15369347237) (lf 15369347237)) (node (lf 12175256455500754599946) (lf 963880277192015930) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108474179749) (lf 7969714097152671875092) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5436219409) (lf 3359091) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 864785690750451752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 8265096218100487585864) (lf 6107619411) (lf 6107619411)) (node (lf 1941733) (lf 127555698163744) (lf 1941733) (lf 1941733))) (node (node (lf 10805764245) (lf 1035922479140667403) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 1080989262411497512) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 101164465954828) (lf 14564384981) (lf 14564384981)) (node (lf 8121147495) (lf 1071971072872398928) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889489084564) (lf 963880277192015879) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530236715075) (lf 9150620983040286703660) (lf 55530236715075) (lf 55530236715075)) (node (lf 105784551419033653416149022) (lf 5903651734897633214476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260681))) (node (node (node (lf 352267) (lf 3178833) (lf 352267) (lf 352267)) (node (lf 127005875364007) (lf 963856087936090140) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249052440094292082700) (lf 1035945568885194810) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040927463) (lf 1044928582104989718) (lf 16040927463) (lf 16040927463))) (node (node (lf 3422740499) (lf 3473789) (lf 3422740499) (lf 3422740499)) (node (lf 11745452199) (lf 1116992771199516712) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 8265123246295321624660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317645164718) (lf 828759099465662500) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12416458889) (lf 1026920779927552054) (lf 12416458889) (lf 12416458889)) (node (lf 136902151184567) (lf 900814488306401324) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 999913474338046032) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 1071984268622544976) (lf 2039929) (lf 2039929))) (node (node (lf 10805829783) (lf 1008923973604081750) (lf 10805829783) (lf 10805829783)) (node (lf 954873085387358340) (lf 8265006136212335362102) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 53332690018337) (lf 828752500785184780) (lf 53332690018337) (lf 53332690018337)) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 1035953267949748324) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852101) (lf 8412679167994082541622) (lf 48933703852101) (lf 48933703852101)) (node (lf 8302034753247350751392) (lf 127555697999884) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 253963) (lf 3539291) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 9150485866255372320796) (lf 11745468587) (lf 11745468587)) (node (lf 1958095) (lf 8412616123096857378880) (lf 1958095) (lf 1958095)) (node (lf 136904835899593) (lf 8191120065332397817882) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295408787) (lf 1080949679992307723) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607917) (lf 954873077803057192) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384979) (lf 8855446079352376918102) (lf 14564384979) (lf 14564384979)) (node (lf 132506789224625) (lf 7969786166841337839658) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981871590655615114) (lf 125351036928011) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 3959873583) (lf 8265042159511796252716) (lf 3959873583) (lf 3959873583)) (node (lf 990912328639266970) (lf 7969786148149640167432) (lf 990912328639266970) (lf 990912328639266970)) (lf 1711431637323710524))) (node (node (node (lf 4630683653) (lf 3391789) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 981870486713860124) (lf 15235080355) (lf 15235080355)) (node (lf 15638012041) (lf 9150620988537844842550) (lf 15638012041) (lf 15638012041)) (node (lf 15504007331) (lf 7674521155976508391444) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 3359079) (lf 1695919) (lf 1695919)) (node (lf 90673421238057828838834188) (lf 8855419025868775440412) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353681) (lf 8265123235300205346880) (lf 132506252353681) (lf 132506252353681)) (node (lf 130857723248810) (lf 8191291202118238208026) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10256632915856606773254) (lf 819749699509993516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416606373) (lf 1080981565829988392) (lf 12416606373) (lf 12416606373)) (node (lf 53332287348809) (lf 8486529217773582450784) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023651) (lf 8191327243009885143088) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663781805736280076) (lf 981890277923356679) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 8265123224305089069100) (lf 1614019) (lf 1614019)) (node (lf 15101305045) (lf 828743704692031500) (lf 15101305045) (lf 15101305045)) (lf 3195139))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1035937872303685690) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1044961022799544484) (lf 972878684514615316) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 981879282806915112) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 8043744296414825070664) (lf 14698586323) (lf 14698586323)) (node (lf 15906676909) (lf 8781587015776552484896) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805764233) (lf 100064886734902) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669463) (lf 1117024657037197352) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 936833392740794394) (lf 136903762043081) (lf 136903762043081)) (node (lf 974935) (lf 130857454469230) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 963886877818667092) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 954863182198292534) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025162959) (lf 828747003226963980) (lf 123710025162959) (lf 123710025162959)) (lf 3195149))) (node (node (node (lf 1400971) (lf 3391829) (lf 1400971) (lf 1400971)) (node (lf 126456052433063) (lf 1035913683047759900) (lf 126456052433063) (lf 126456052433063)) (node (lf 12249124504285802430476) (lf 1035947767908483130) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 15638257831) (lf 1071957876451164182) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 117653516009512) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792662171728) (lf 936849888569327652) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 828750302433935496) (lf 1080963975456096310) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 2039993) (lf 1008900880973905964) (lf 2039993) (lf 2039993)) (node (lf 12765570287955625001034) (lf 6272523563778688778248) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 206716307144792)) (node (node (lf 14966579351) (lf 1080981565829988363) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276696404100) (lf 9150449851752004452406) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 53332287299617) (lf 7453232280287582666764) (lf 53332287299617) (lf 53332287299617)) (lf 3227927))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 1026940568519524363) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503843529) (lf 8412616117599299239990) (lf 15503843529) (lf 15503843529)) (node (lf 123710025212113) (lf 7969759128750899150860) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 80999653353768227677749252) (lf 3408215) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 7896071240443822080028) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 1080987063388209210) (lf 6375989323) (lf 6375989323)) (node (lf 16040911015) (lf 6051252716781923729434) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013756563) (lf 85764591550475) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 131948912001064) (lf 62125695672361) (lf 62125695672361)) (node (lf 990910679573217428) (lf 8486529211176512684116) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107185) (lf 7969786164642314584102) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972878685320413320) (lf 109955995090955) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362575931) (lf 7379562415175108132908) (lf 4362575931) (lf 4362575931)) (node (lf 122610379350219) (lf 5903651732698609958920) (lf 122610379350219) (lf 122610379350219)) (lf 141303956185273))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 1080990361923141643) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1477229061188648968) (lf 8412697182392592056374) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1859683) (lf 1044946173620207628) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 3342687) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 8486457122796149047324) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965257) (lf 8265096213702441074752) (lf 7583965257) (lf 7583965257)) (node (lf 1117020816129425608) (lf 7969786158045244817434) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1286293) (lf 9328607272) (lf 1286293) (lf 1286293)) (node (lf 1080961229026328720) (lf 1117002666804314152) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384919) (lf 8855473100950141190230) (lf 14564384919) (lf 14564384919)) (node (lf 9445818464107209818288) (lf 1071957877793341482) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143888236557) (lf 131950724382778) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187618913386528) (lf 8265096202707324796972) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 761947) (lf 1044942874816839688) (lf 761947) (lf 761947)) (lf 909407))) (node (node (node (lf 10000375941) (lf 3178801) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 774704901707366428) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668971721) (lf 981890277923356730) (lf 128107668971721) (lf 128107668971721)) (node (lf 13134604257418382426148) (lf 7453178241490100633620) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 3288473613) (lf 3342703) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 8486529180390187106332) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906933904) (lf 8486511185782886891584) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584194661) (lf 7674593220167616217120) (lf 7584194661) (lf 7584194661))) (node (node (lf 12282159251) (lf 954857684640038923) (lf 12282159251) (lf 12282159251)) (node (lf 101167016476820) (lf 1080983764853276712) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526426865737) (lf 9150621013826612281444) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 972885284000301124) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682651) (lf 1026926274868150283) (lf 121506840682651) (lf 121506840682651)) (node (lf 1728707) (lf 8412724198492798189612) (lf 1728707) (lf 1728707)) (node (lf 53332690034775) (lf 8191020978444014092300) (lf 53332690034775) (lf 53332690034775)) (lf 3285391))) (node (node (node (lf 9731907717) (lf 3342667) (lf 9731907717) (lf 9731907717)) (node (lf 56628540203047) (lf 8264961085922410414108) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241787973) (lf 1008922871206674490) (lf 6241787973) (lf 6241787973)) (node (lf 13208400242012121219110) (lf 1044953870738587668) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14027071633) (lf 3539321) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 8855464086054305038408) (lf 14430134419) (lf 14430134419)) (node (lf 7449927759) (lf 6494001601647080685604) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139159) (lf 963870385144250422) (lf 14564139159) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 7896026213243641315372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 101166210785318) (lf 15101272277) (lf 15101272277)) (node (lf 16712130791) (lf 1044953873959813188) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595991) (lf 1008922874092453972) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1035927976698921014) (lf 125907571876035) (lf 125907571876035)) (node (lf 8265145767599913156766) (lf 1044919785340747788) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211535)))) (node (node (node (node (lf 286731) (lf 3375389) (lf 286731) (lf 286731)) (node (lf 10625756967207516225552) (lf 1117012562409111563) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503909071) (lf 8265096208204882935862) (lf 15503909071) (lf 15503909071)) (node (lf 123710025113761) (lf 8191147079233580695564) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 702640716170477700) (lf 3277145) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1333091880732491784) (lf 8486367050803601473564) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1712335) (lf 1117018059967332410) (lf 1712335) (lf 1712335)) (node (lf 136904835916005) (lf 7674566195271317061658) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46731190509587) (lf 864776894657298443) (lf 46731190509587) (lf 46731190509587)) (node (lf 91880723694654925561987088) (lf 963875879145439272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 9150621005030519259220) (lf 1761367) (lf 1761367)) (node (lf 141303419363537) (lf 936849888703545382) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 85232590831888008332066826) (lf 117653516009483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 122610245066955) (lf 828752500516749320) (lf 122610245066955) (lf 122610245066955)) (lf 1153058410315055288))) (node (node (node (lf 872488965) (lf 3408169) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 1117024657037197323) (lf 2886000675) (lf 2886000675)) (node (lf 15638012101) (lf 8412724203990356328502) (lf 15638012101) (lf 15638012101)) (node (lf 6913024035) (lf 8781587004781436207116) (lf 6913024035) (lf 6913024035))) (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 33538124898317) (lf 8265105201110486532124) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192777) (lf 9150539929242110165056) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040960203) (lf 972878684917268506) (lf 16040960203) (lf 16040960203))) (node (node (lf 1745045) (lf 125353654517800) (lf 1745045) (lf 1745045)) (node (lf 1466419) (lf 1026937269984591912) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 8855446081551400173658) (lf 14967038103) (lf 14967038103)) (node (lf 958515) (lf 936849889374634032) (lf 958515) (lf 958515))) (node (node (lf 33537051025421) (lf 900825483422728203) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115221553312) (lf 9150539918246993887276) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510321693) (lf 5534689831825006821388) (lf 6510321693) (lf 6510321693)) (lf 17249018049))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 8043555121041219354652) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1080969471201902650) (lf 1663051) (lf 1663051)) (node (lf 125909316706469) (lf 6125039689778361270292) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957257) (lf 3457393) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 9150666010240467468316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 9150666030031676768320) (lf 6107603027) (lf 6107603027)) (node (lf 7315693613) (lf 1044931881311010848) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429905047) (lf 1026915279751708683) (lf 14429905047) (lf 14429905047)) (node (lf 3691405335) (lf 1080987063388209192) (lf 3691405335) (lf 3691405335)) (node (lf 123709622509781) (lf 666609718516678668) (lf 123709622509781) (lf 123709622509781)) (node (lf 958549) (lf 127556906319946) (lf 958549) (lf 958549))) (node (node (lf 121506840682637) (lf 1116998270033264704) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 828744804203675660) (lf 6510338079) (lf 6510338079)) (lf 3178761))) (node (node (node (lf 1138699) (lf 3457357) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 864776894657544220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6241689613) (lf 1117009263874179130) (lf 6241689613) (lf 6241689613)) (node (lf 15638257891) (lf 1044923084546768918) (lf 15638257891) (lf 15638257891))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 1008906378532012072) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 8486466160781729382484) (lf 1744981) (lf 1744981)) (node (lf 16175194287) (lf 828755800930730020) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416360585) (lf 1008906381418037302) (lf 12416360585) (lf 12416360585)) (node (lf 1515703) (lf 8855256905078282829868) (lf 1515703) (lf 1515703)) (node (lf 136904298930377) (lf 999895882152001584) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781943) (lf 8781623070961850581072) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 1080980468130512980) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 7822284278442500816950) (lf 125907571875973) (lf 125907571875973)) (node (lf 1004422578034032798) (lf 7453205258689818394636) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3326223)))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 1117015860944044043) (lf 123708011454623) (lf 123708011454623)) (node (lf 126458200178888) (lf 9150539923744552026166) (lf 126458200178888) (lf 126458200178888)) (node (lf 123709622460577) (lf 936849886958714892) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 139275) (lf 3440987) (lf 139275) (lf 139275)) (node (lf 10994466657705893576714) (lf 8043681221830785957916) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 7896107289032050409536) (lf 14966972619) (lf 14966972619)) (node (lf 136904835915977) (lf 7231889373497756303386) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1243039678052057092) (lf 1026906483658555403) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 132503030849709) (lf 1035933474257109032) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419557713788950) (lf 8855419057754612645974) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507057660081) (lf 1071957877524906022) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120407194820755) (lf 123151745236999) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362526767) (lf 9150449846254446313516) (lf 4362526767) (lf 4362526767)) (node (lf 999920078253867210) (lf 7969741112153366380552) (lf 999920078253867210) (lf 999920078253867210)) (lf 893021))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 85765799608348) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 8486529194683838267446) (lf 14027399305) (lf 14027399305)) (node (lf 15369789603) (lf 1044957168736649228) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695883) (lf 3457381) (lf 1695883) (lf 1695883)) (node (lf 90673421238059478307651620) (lf 8265123215508996046876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353737) (lf 8486466149786613104704) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040681643) (lf 7674728324857902694426) (lf 16040681643) (lf 16040681643))) (node (node (lf 14295408773) (lf 136347495235595) (lf 14295408773) (lf 14295408773)) (node (lf 1466515) (lf 1008923970718318632) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 9150612001129799385178) (lf 53332287348821) (lf 53332287348821)) (node (lf 811059) (lf 7674728336952530599984) (lf 811059) (lf 811059))) (node (node (lf 51129505521677) (lf 954868683447631936) (lf 51129505521677) (lf 51129505521677)) (node (lf 1153027619828400288) (lf 8486466138791496826924) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101305051) (lf 6124985642184786214924) (lf 15101305051) (lf 15101305051)) (lf 1157561459784024256))) (node (node (node (lf 188423) (lf 3408193) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 8855211860285916020764) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198019) (lf 981894675969933370) (lf 13893198019) (lf 13893198019)) (node (lf 130307497435301) (lf 828753600833699860) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9731940489) (lf 3473779) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 900814488306286632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151171) (lf 8412670170690432434248) (lf 5839151171) (lf 5839151171)) (node (lf 1941677) (lf 7674728328156437577760) (lf 1941677) (lf 1941677))) (node (node (lf 10134659209) (lf 1080958476085461003) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957911) (lf 1117018059967332392) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 936825696159399948) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 999917876880851032) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084556) (lf 1008916274136809479) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5704818755) (lf 9150666019036560490540) (lf 5704818755) (lf 5704818755)) (node (lf 123710025195735) (lf 6051225687487578062860) (lf 123710025195735) (lf 123710025195735)) (lf 3293449))) (node (node (node (lf 614411) (lf 3244369) (lf 614411) (lf 614411)) (node (lf 100067236438178) (lf 981870486714007580) (lf 100067236438178) (lf 100067236438178)) (node (lf 12249124497688330010636) (lf 1080981565829988410) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 131407277777063) (lf 1044931880639922198) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5570224147) (lf 3506557) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 105557411708968) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 8412697198885266473044) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 7674638258362913259556) (lf 1974385) (lf 1974385))) (node (node (lf 14563942537) (lf 1035927976698888203) (lf 14563942537) (lf 14563942537)) (node (lf 16711622839) (lf 954857684640153644) (lf 16711622839) (lf 16711622839)) (node (lf 9150593986187843240136) (lf 5460866824533992112136) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1693419988264583256) (lf 1044957173836922968) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14966595743) (lf 1026938369496236043) (lf 14966595743) (lf 14966595743)) (node (lf 1026930679425286276) (lf 8412580088802280210486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332689952801) (lf 7969732107153134878732) (lf 53332689952801) (lf 53332689952801)) (lf 3277077)))) (node (node (node (node (lf 1204363) (lf 3244321) (lf 1204363) (lf 1204363)) (node (lf 123708011454621) (lf 1080989262411497483) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120437257) (lf 8486466144289054965814) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005191840) (lf 1071957875780075532) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 385035) (lf 3162463) (lf 385035) (lf 385035)) (node (lf 11611234467) (lf 7896161312436369653788) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 8855337980866691924032) (lf 16040845519) (lf 16040845519)) (node (lf 136905372803273) (lf 1044928582373425178) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537312403) (lf 1116978477548142603) (lf 10537312403) (lf 10537312403)) (node (lf 132503030833297) (lf 1008916274136809512) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 9150593984532266614870) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419117745) (lf 1044931881982099498) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 981870491076804746) (lf 125353654517818) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 483383) (lf 8412616112101741101100) (lf 483383) (lf 483383)) (node (lf 999919527894007962) (lf 1044931879700398088) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105581))) (node (node (node (lf 9463472261) (lf 3440941) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 1008892084880736284) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035269) (lf 9150666024534118629430) (lf 128107132035269) (lf 128107132035269)) (node (lf 1859779) (lf 6051225691885624573972) (lf 1859779) (lf 1859779))) (node (node (lf 927837191354318986) (lf 3424615) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 90673421238059478307602444) (lf 9150566931048665137180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1080987069898670280) (lf 8412697187890150195264) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 130857723052202) (lf 1044949473094664218) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10256777031044682629126) (lf 94561892663307) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12013838485) (lf 1117010363385823272) (lf 12013838485) (lf 12013838485)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023635) (lf 1044953872617635888) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663780156267462668) (lf 981890277923356683) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624713411) (lf 8412697176895033917484) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 7231790286609372577804) (lf 15101304989) (lf 15101304989)) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 3522881) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 7379517370382741323804) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436432453) (lf 1080973869248479290) (lf 5436432453) (lf 5436432453)) (node (lf 1062975421309026468) (lf 127555698065428) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10805715081) (lf 3424633) (lf 10805715081) (lf 10805715081)) (node (lf 401455) (lf 1008900880973791272) (lf 401455) (lf 401455)) (node (lf 14295916739) (lf 8265105225299742343240) (lf 14295916739) (lf 14295916739)) (node (lf 1957999) (lf 8191327234213792120864) (lf 1957999) (lf 1957999))) (node (node (lf 12416458903) (lf 864791188308672523) (lf 12416458903) (lf 12416458903)) (node (lf 100617327796375) (lf 819749694074175532) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 999883787524096026) (lf 14564384969) (lf 14564384969)) (node (lf 974903) (lf 7969903274725300846660) (lf 974903) (lf 974903))) (node (node (lf 2214846491) (lf 981901273039798279) (lf 2214846491) (lf 2214846491)) (node (lf 46734143692805) (lf 963870381587251254) (lf 46734143692805) (lf 46734143692805)) (node (lf 123710025162911) (lf 7453178237092054122508) (lf 123710025162911) (lf 123710025162911)) (lf 3244301))) (node (node (node (lf 1663115) (lf 3424597) (lf 1663115) (lf 1663115)) (node (lf 1035927981531652258) (lf 1080949679992553500) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 1080983764853276730) (lf 1695823) (lf 1695823)) (node (lf 16040911075) (lf 7969930271034297679894) (lf 16040911075) (lf 16040911075))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 119852807700520) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237829) (lf 8412724220483030745172) (lf 121510599237829) (lf 121510599237829)) (node (lf 1657386792662171696) (lf 127555698196516) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 972865490509791368) (lf 1116992771199516683) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16711688377) (lf 1026915279751823404) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287955625000986) (lf 1044912088490803208) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 141303956300009)) (node (node (lf 1318945) (lf 1080981567642140758) (lf 1318945) (lf 1318945)) (node (lf 13893181635) (lf 7822320307239519846454) (lf 13893181635) (lf 13893181635)) (node (lf 12986944728738600517712) (lf 1044926382410612748) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277079))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (node (lf 10625612834976808796176) (lf 1026940571136852058) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15503909065) (lf 8855337975369133785142) (lf 15503909065) (lf 15503909065)) (node (lf 123710025179345) (lf 1044928581433901068) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95118293082253) (lf 3424599) (lf 95118293082253) (lf 95118293082253)) (node (lf 1333091880732508196) (lf 8043645193033766928412) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731147) (lf 1117015860944044090) (lf 7449731147) (lf 7449731147)) (node (lf 16577781927) (lf 6125039693076896153626) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161240211) (lf 819740903416971292) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 136347495383080) (lf 62126769446957) (lf 62126769446957)) (node (lf 972894631594852500) (lf 8855464092651374805076) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363561) (lf 1044931881713664038) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269787) (lf 109960491499578) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 7822284272944942678060) (lf 4094124077) (lf 4094124077)) (node (lf 122610379350171) (lf 6272586614173472079880) (lf 122610379350171) (lf 122610379350171)) (lf 136904835801273))) (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 1080990363735162982) (lf 1335331) (lf 1335331)) (node (lf 1477229061658451976) (lf 8486484158687564480566) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 6913040483) (lf 8781559983183671934988) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 3408225) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 7584096337) (lf 8412670166292385923136) (lf 7584096337) (lf 7584096337)) (node (lf 1117024664621465800) (lf 8191147086930162090010) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14295474325) (lf 105557411561483) (lf 14295474325) (lf 14295474325)) (node (lf 8855301943827497320592) (lf 963886874261880872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967038163) (lf 9150666042126304673878) (lf 14967038163) (lf 14967038163)) (node (lf 9445818464106941382832) (lf 7969876238833885413418) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 33537319477275) (lf 136347495383051) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115288670369) (lf 8412670155297269645356) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241869853) (lf 8191291192222633558024) (lf 6241869853) (lf 6241869853)) (lf 210014640652382))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (node (lf 55528088969221) (lf 7084324429206577840156) (lf 55528088969221) (lf 55528088969221)) (node (lf 128107132035209) (lf 1008911876090232890) (lf 128107132035209) (lf 128107132035209)) (node (lf 13134604253569890156580) (lf 7674539170375017906196) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5435957261) (lf 3375473) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 8855464061865049227292) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898621072) (lf 9150593972437638709312) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 925805) (lf 7969759139746015428640) (lf 925805) (lf 925805))) (node (node (lf 14429642899) (lf 963864884028997643) (lf 14429642899) (lf 14429642899)) (node (lf 11946721428) (lf 1117012562409111592) (lf 11946721428) (lf 11946721428)) (node (lf 66526963769417) (lf 9150666049822886068324) (lf 66526963769417) (lf 66526963769417)) (node (lf 135255098540210) (lf 127556503666756) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 86322065875085) (lf 1035933474257109003) (lf 86322065875085) (lf 86322065875085)) (node (lf 1859779) (lf 8486511174787770613804) (lf 1859779) (lf 1859779)) (node (lf 6510338139) (lf 1044916486805815308) (lf 6510338139) (lf 6510338139)) (lf 3318163))) (node (node (node (lf 13490004101) (lf 3375437) (lf 13490004101) (lf 13490004101)) (node (lf 88858040197222780681601030) (lf 8412535038512355262492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315529797) (lf 1026937269984591930) (lf 7315529797) (lf 7315529797)) (node (lf 1612353544697692198) (lf 5903651740395191353366) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 385063) (lf 100059450884136) (lf 385063) (lf 385063)) (node (lf 14698569923) (lf 9150666034429723279432) (lf 14698569923) (lf 14698569923)) (node (lf 13503521126143398363182) (lf 828753601907441700) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805747849) (lf 981884780365135879) (lf 10805747849) (lf 10805747849)) (node (lf 1107986675685179542) (lf 8043600165833586163756) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136903762026697) (lf 127554489851942) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712130775) (lf 7969930299621600002122) (lf 16712130775) (lf 16712130775))) (node (node (lf 253979) (lf 1026937269984591883) (lf 253979) (lf 253979)) (node (lf 125908377182403) (lf 1080963973643714614) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708973726) (lf 6051252709085342334988) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244303)))) (node (node (node (node (lf 286739) (lf 3391773) (lf 286739) (lf 286739)) (node (lf 10805829789) (lf 1026943867054456843) (lf 10805829789) (lf 10805829789)) (node (lf 117661570236610) (lf 8412670160794827784246) (lf 117661570236610) (lf 117661570236610)) (node (lf 123709890961617) (lf 1044931879968833548) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 774698310208405636) (lf 3342681) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1400875) (lf 8855301932278463594524) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1117019159478976570) (lf 14966989007) (lf 14966989007)) (node (lf 128108608659657) (lf 7969714100451206758426) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46731190509573) (lf 954848892238331932) (lf 46731190509573) (lf 46731190509573)) (node (lf 91882494582086001678942224) (lf 981890277923356712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 9150666041026793046100) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419363505) (lf 972878685722574886) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85232590957989897410068490) (lf 117657073008698) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094009373) (lf 8412580083304722071596) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 7969732104954111623176) (lf 122610245066907) (lf 122610245066907)) (lf 1121531562716496056))) (node (node (node (lf 1409359877) (lf 3424553) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 1117024658312331376) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 8486511180285328752694) (lf 13490495625) (lf 13490495625)) (node (lf 15504023779) (lf 8191327223218675843084) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695889) (lf 3375461) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 8412679153700431380508) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 8043744292016778559552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906463915) (lf 999900282681540634) (lf 15906463915) (lf 15906463915))) (node (node (lf 10537312389) (lf 126450682626059) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 1080980466318344232) (lf 3959873587) (lf 3959873587)) (node (lf 16577650839) (lf 9150593986731289870426) (lf 16577650839) (lf 16577650839)) (node (lf 974947) (lf 972878686393663536) (lf 974947) (lf 974947))) (node (node (lf 18143888187405) (lf 900825487919087680) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441873584) (lf 8043744281021662281772) (lf 140750441873584) (lf 140750441873584)) (node (lf 761941) (lf 5682263784414951669772) (lf 761941) (lf 761941)) (lf 17248952545))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 8264916049926136627228) (lf 15369281699) (lf 15369281699)) (node (lf 6107553867) (lf 1116998268757737530) (lf 6107553867) (lf 6107553867)) (node (lf 130307766132933) (lf 828750302298767380) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 819749693805658152) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933443) (lf 7896161336625625464904) (lf 5704933443) (lf 5704933443)) (node (lf 892973) (lf 936849888300892192) (lf 892973) (lf 892973))) (node (node (lf 118209782145171) (lf 1026915282369413164) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691307031) (lf 1117015860944044072) (lf 3691307031) (lf 3691307031)) (node (lf 119311441764553) (lf 720652914045222924) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023543) (lf 972891881070067792) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 954873077803057159) (lf 121506572181645) (lf 121506572181645)) (node (lf 4899512387) (lf 8855464070661142249516) (lf 4899512387) (lf 4899512387)) (node (lf 6376087639) (lf 7453160222693544607756) (lf 6376087639) (lf 6376087639)) (lf 3211529))) (node (node (node (lf 106507) (lf 3490125) (lf 106507) (lf 106507)) (node (lf 100617059360931) (lf 900805692213379100) (lf 100617059360931) (lf 100617059360931)) (node (lf 7315431437) (lf 1008923970718318650) (lf 7315431437) (lf 7315431437)) (node (lf 128108608643239) (lf 828752501456273430) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1026920777309929512) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 8855401042256591503444) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911055) (lf 7969759141945038684196) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563844233) (lf 1026920777309929479) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 9150404810258172526636) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 15570763893) (lf 15101272265) (lf 15101272265)) (node (lf 16577650871) (lf 1044957173300052048) (lf 16577650871) (lf 16577650871))) (node (node (lf 778271) (lf 1117009263874179083) (lf 778271) (lf 778271)) (node (lf 125908377182341) (lf 7896071254737473241142) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 7969714092754625363980) (lf 1843297) (lf 1843297)) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 1117015862219309152) (lf 10805813393) (lf 10805813393)) (node (lf 126458200178882) (lf 8043744286519220420662) (lf 126458200178882) (lf 126458200178882)) (node (lf 141302345375905) (lf 972878683977744396) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 253969) (lf 3473755) (lf 253969) (lf 253969)) (node (lf 10994520702001000833034) (lf 8265042150715703230492) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16040714443) (lf 8043681241621995257920) (lf 16040714443) (lf 16040714443)) (node (lf 136905372803301) (lf 7674611231267590848538) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1243039678521843716) (lf 1026906486276390940) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 132504104607919) (lf 1080969471201902632) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856315822102) (lf 8412724221582542372950) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 141303419314385) (lf 1044953871946547238) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 711654513434574986) (lf 123151745237003) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 532535) (lf 7822320301741961707564) (lf 532535) (lf 532535)) (node (lf 999920078253867162) (lf 1044926382142177288) (lf 999920078253867162) (lf 999920078253867162)) (lf 892989))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 864776894657396764) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 8855464076158700388406) (lf 15638143177) (lf 15638143177)) (node (lf 1892579) (lf 8781650055176219508748) (lf 1892579) (lf 1892579))) (node (node (lf 1433759) (lf 3506533) (lf 1433759) (lf 1433759)) (node (lf 90673421184014633310388236) (lf 8412697168098940895260) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085524113) (lf 8855401031261475225664) (lf 123709085524113) (lf 123709085524113)) (node (lf 15235375275) (lf 7969903251635556663322) (lf 15235375275) (lf 15235375275))) (node (node (lf 1237015) (lf 136348770959400) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1026938369496236072) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 8855473103149164445786) (lf 48934106603593) (lf 48934106603593)) (node (lf 679987) (lf 7969930285327948841008) (lf 679987) (lf 679987))) (node (node (lf 33537050976269) (lf 963875879145439243) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 8855401020266358947884) (lf 1597507) (lf 1597507)) (node (lf 14832853205) (lf 6272559594774731063308) (lf 14832853205) (lf 14832853205)) (lf 3162371))) (node (node (node (lf 319495) (lf 3440961) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 9150359765465805717532) (lf 15369281669) (lf 15369281669)) (node (lf 14698537163) (lf 1008916274136809530) (lf 14698537163) (lf 14698537163)) (node (lf 1062977070778040516) (lf 7674638249566820237332) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10805715085) (lf 3252619) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 954857684640038952) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 8855392028460266979400) (lf 5839151123) (lf 5839151123)) (node (lf 16175177957) (lf 7969930276531855818784) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416376981) (lf 1116987273641295883) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 1080990361923141672) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 999876090942701580) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 127557845844056) (lf 8121147447) (lf 8121147447))) (node (node (lf 990878240020267148) (lf 1008916274136809483) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704851525) (lf 864791188308705334) (lf 5704851525) (lf 5704851525)) (node (lf 123710025195727) (lf 6125012663782550487052) (lf 123710025195727) (lf 123710025195727)) (lf 3326217))) (node (node (node (lf 1155211) (lf 3342673) (lf 1155211) (lf 1155211)) (node (lf 126455515504802) (lf 1008892084880883740) (lf 126455515504802) (lf 126455515504802)) (node (lf 12249124504285802479628) (lf 1117010363385823290) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16577798375) (lf 936849887629803542) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 109955995090984) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 8486484175180238897236) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946257) (lf 7969786163542802956324) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14564139169) (lf 1035927979182309430) (lf 14564139169) (lf 14564139169)) (node (lf 1581241) (lf 963864884029112364) (lf 1581241) (lf 1581241)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 206716307161204) (lf 1071984269159415896) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10671579287) (lf 1026938372113596502) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 8486367065097252634678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332555800609) (lf 1044925282898968588) (lf 53332555800609) (lf 53332555800609)) (lf 3162391)))) (node (node (node (node (lf 1335435) (lf 3277089) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 1080989264223535204) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 8855401025763917086774) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445746397716005126304) (lf 7969876222341210996748) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 647179) (lf 3244383) (lf 647179) (lf 647179)) (node (lf 11745452195) (lf 8043735265026314502172) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 9150485886046581620800) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063176) (lf 8781415875692177211418) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117108525670547) (lf 100059182333963) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607889) (lf 1026930672914726952) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967054551) (lf 8486529212276024311894) (lf 14967054551) (lf 14967054551)) (node (lf 9445818464107210014928) (lf 936849888971980842) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 981871590588432522) (lf 126450682773515) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 483359) (lf 9150485875051465343020) (lf 483359) (lf 483359)) (node (lf 1810525) (lf 936849886690279432) (lf 1810525) (lf 1810525)) (lf 2105565))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 1026906483658653724) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 900825483422728250) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859747) (lf 6125012668180596998164) (lf 1859747) (lf 1859747))) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 8412724189696705167388) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322158224) (lf 8486484164185122619456) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 129757540335786) (lf 8191327230915257237530) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10256777044238822162438) (lf 94567328596012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416491669) (lf 1008926169741606952) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882121) (lf 9150612004428334268512) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023603) (lf 1044957171152568368) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663781805736230924) (lf 981890281211904064) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161584323) (lf 8486484153190006341676) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 7453151215494289850380) (lf 14832803997) (lf 14832803997)) (lf 3227907))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724216359) (lf 7822239228152575868956) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315529803) (lf 1117002666804314170) (lf 7315529803) (lf 7315529803)) (node (lf 1062977070777794724) (lf 7674728321559367811092) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 1026915279751708712) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 9150548940839411433544) (lf 14295916691) (lf 14295916691)) (node (lf 7584211047) (lf 1044953871543894048) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563942551) (lf 864791193341919286) (lf 14563942551) (lf 14563942551)) (node (lf 828762948696850582) (lf 7084369473998944649260) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16711885015) (lf 792721503199559712) (lf 16711885015) (lf 16711885015)) (node (lf 7986798679) (lf 7969930296323065118788) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846487) (lf 981901273039798283) (lf 2214846487) (lf 2214846487)) (node (lf 6778691653) (lf 981884780365168694) (lf 6778691653) (lf 6778691653)) (node (lf 122610245099727) (lf 7674539165976971395084) (lf 122610245099727) (lf 122610245099727)) (lf 3260685))) (node (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 26940786663461) (lf 1116978477548388380) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 1117012562409111610) (lf 5436465227) (lf 5436465227)) (node (lf 15504007335) (lf 8191291199919214952470) (lf 15504007335) (lf 15504007335))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 123151745237032) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307415701) (lf 8486511196778003169364) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488510795824) (lf 7969903257133114802212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 972878685320429716) (lf 1116992772475125814) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4094124083) (lf 1035922479140782124) (lf 4094124083) (lf 4094124083)) (node (lf 12765570287955624935450) (lf 5682263782215928414216) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 141303956299993)) (node (node (lf 35736342749213) (lf 1117010363385823243) (lf 35736342749213) (lf 35736342749213)) (node (lf 14430052547) (lf 7896107283534492270646) (lf 14430052547) (lf 14430052547)) (node (lf 12986944728738600517664) (lf 828755799320117260) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293463))))) (node (node (node (node (node (lf 155655) (lf 3277083) (lf 155655) (lf 155655)) (node (lf 10625756950164884652048) (lf 1035947767908483083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14430101699) (lf 9150485880549023481910) (lf 14430101699) (lf 14430101699)) (node (lf 123710025179297) (lf 828759097855049740) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293049477) (lf 3490135) (lf 95118293049477) (lf 95118293049477)) (node (lf 1333088032240467976) (lf 8265006121918684200988) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449862223) (lf 1035953265466703930) (lf 7449862223) (lf 7449862223)) (node (lf 9076870068535266394278) (lf 6272613645666841002010) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7748434236364146507923) (lf 85765799510027) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 900825483422728232) (lf 62126769446953) (lf 62126769446953)) (node (lf 990909030104334484) (lf 9150611997831264501844) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074449) (lf 882806693175001126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738724379) (lf 116553870163979) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 7896071249239915102252) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 7453178234893030866952) (lf 121510733439179) (lf 121510733439179)) (lf 1153058410315186392))) (node (node (node (lf 873787397950750852) (lf 3260711) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2617548835) (lf 1117019159478976523) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 8855419040162426601526) (lf 14027399365) (lf 14027399365)) (node (lf 6778806339) (lf 7969930265536739541004) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187979) (lf 3440993) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223377) (lf 8486457142587358347328) (lf 6510223377) (lf 6510223377)) (node (lf 1117024664621449416) (lf 909828290133966874) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1220741) (lf 123151745089547) (lf 1220741) (lf 1220741)) (node (lf 1080969475564880016) (lf 981901273039798312) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134423) (lf 8412724223781565628506) (lf 14430134423) (lf 14430134423)) (node (lf 9445818463007429755056) (lf 7969930282029413957674) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 15944730714125) (lf 136348770959418) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695649) (lf 8486457131592242069548) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321749) (lf 1044949471886704648) (lf 6510321749) (lf 6510321749)) (lf 17249018097))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 10773096719422698307588) (lf 7379472334386467536924) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107668906121) (lf 1026926274868150330) (lf 128107668906121) (lf 128107668906121)) (node (lf 13134604257418382180388) (lf 7969687075554907602964) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 2214731785) (lf 3408241) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577765) (lf 9150611967044938924060) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 9150611986836148224064) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 828759099197227040) (lf 7584194605) (lf 7584194605))) (node (node (lf 12282224791) (lf 981879282806915083) (lf 12282224791) (lf 12282224791)) (node (lf 12349374612) (lf 1026943867054456872) (lf 12349374612) (lf 12349374612)) (node (lf 12691792317210438565960) (lf 9150666050922397696102) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 991349) (lf 936859785516154954) (lf 991349) (lf 991349))) (node (node (lf 121506572230797) (lf 1080969471201902603) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 8855446056262632734764) (lf 14161633475) (lf 14161633475)) (node (lf 6510338135) (lf 8781316788803793485836) (lf 6510338135) (lf 6510338135)) (lf 3482023))) (node (node (node (lf 13490069641) (lf 3391821) (lf 13490069641) (lf 13490069641)) (node (lf 88859811084653856798556166) (lf 8486322014807327686684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383245) (lf 1035944469373550650) (lf 5436383245) (lf 5436383245)) (node (lf 1612353545167495206) (lf 7674539171474529533974) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 864791188308672552) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 8265105231896812109908) (lf 14698569875) (lf 14698569875)) (node (lf 16175194343) (lf 7969741127546529169444) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416458901) (lf 981884783653765174) (lf 12416458901) (lf 12416458901)) (node (lf 1107986125593821334) (lf 8264961094718503436332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 101166881873968) (lf 14564368585) (lf 14564368585)) (node (lf 16712130743) (lf 1044953874362466378) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 1026937272601968724) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 1116992771199549494) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926708908190) (lf 6125039685380314759180) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260687)))) (node (node (node (node (lf 548883) (lf 3440925) (lf 548883) (lf 548883)) (node (lf 12953329823) (lf 1035951066443415563) (lf 12953329823) (lf 12953329823)) (node (lf 126457663258818) (lf 8486457137089800208438) (lf 126457663258818) (lf 126457663258818)) (node (lf 123709890896033) (lf 882806691430170636) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 774704907479523466) (lf 3359067) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 32438613270563) (lf 9150449837458353291292) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040730831) (lf 1117024657037197370) (lf 16040730831) (lf 16040730831)) (node (lf 136905372803303) (lf 828753601236353050) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1243008891726479364) (lf 981870490002604060) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 91882494649641645491159056) (lf 1008911876090232872) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12618104422856315822162) (lf 8412697199984778100822) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132507191877809) (lf 999900283486847014) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120407194837147) (lf 119852807700491) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362559543) (lf 8486367059599694495788) (lf 4362559543) (lf 4362559543)) (node (lf 122610245001371) (lf 1044925282630533128) (lf 122610245001371) (lf 122610245001371)) (lf 1153058409375531192))) (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 774704900767809564) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 8855446061760190873654) (lf 14564335817) (lf 14564335817)) (node (lf 1876195) (lf 1044953870201716748) (lf 1876195) (lf 1876195))) (node (node (lf 1302667) (lf 3391845) (lf 1302667) (lf 1302667)) (node (lf 33538393350157) (lf 8486466129995403804700) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573321) (lf 8265105220901695832128) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040878283) (lf 127555698114586) (lf 16040878283) (lf 16040878283))) (node (node (lf 117108525670533) (lf 126453166161960) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499315) (lf 1117009263874179112) (lf 1499315) (lf 1499315)) (node (lf 9076798002144061571222) (lf 8486529214475047567450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974931) (lf 999900284157935664) (lf 974931) (lf 974931))) (node (node (lf 33537319477269) (lf 954868679756480519) (lf 33537319477269) (lf 33537319477269)) (node (lf 140750441873568) (lf 8265105209906579554348) (lf 140750441873568) (lf 140750441873568)) (node (lf 6241820701) (lf 5903624713299868942348) (lf 6241820701) (lf 6241820701)) (lf 17248952513))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185285) (lf 8412490002516081475612) (lf 11611185285) (lf 11611185285)) (node (lf 6107521091) (lf 954873077803057210) (lf 6107521091) (lf 6107521091)) (node (lf 130307766132901) (lf 7674566191972782178324) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436088337) (lf 3506545) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 94561892663336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933395) (lf 8043735289215570313288) (lf 5704933395) (lf 5704933395)) (node (lf 1974509) (lf 972878685319921696) (lf 1974509) (lf 1974509))) (node (node (lf 963870386419851410) (lf 1035922479140667399) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11437512780695877238806) (lf 1035953265466703912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043093) (lf 792710508083281932) (lf 136903762043093) (lf 136903762043093)) (node (lf 991351) (lf 127557308973136) (lf 991351) (lf 991351))) (node (node (lf 720662262378037388) (lf 954873077803057163) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734143692867) (lf 9150611975841031946284) (lf 46734143692867) (lf 46734143692867)) (node (lf 6376054815) (lf 7674521151578461880332) (lf 6376054815) (lf 6376054815)) (lf 3227913))) (node (node (node (lf 221195) (lf 3539277) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 954848888547131420) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285802479684) (lf 1026938369496236090) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 135805726957799) (lf 828753600967917590) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 1080963973643681832) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 9150548947436481200212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 1044928583044513828) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139157) (lf 1026920777309929483) (lf 14564139157) (lf 14564139157)) (node (lf 12953526455) (lf 864785690750566444) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 130854232694894) (lf 16711950553) (lf 16711950553)) (node (lf 1117028512710705334) (lf 8781650092559614853200) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805829787) (lf 1117009265149542484) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276696404162) (lf 8043645207327418089526) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 53332690018385) (lf 8781370831999322030092) (lf 53332690018385) (lf 53332690018385)) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 12953329821) (lf 1035953265466703883) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 8265105215404137693238) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005191888) (lf 999900281742016524) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 647185) (lf 3490139) (lf 647185) (lf 647185)) (node (lf 10994520702000933650442) (lf 8412616103305648078876) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1827023) (lf 8265042170506912530496) (lf 1827023) (lf 1827023)) (node (lf 132506789388489) (lf 7969759136447480545306) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220755) (lf 1035913683047514123) (lf 1220755) (lf 1220755)) (node (lf 106114751766673) (lf 1116998268757737512) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672278) (lf 8486511197877514797142) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419314353) (lf 828759099868315690) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8043492070650799079562) (lf 123154631229498) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532527) (lf 7896107278036934131756) (lf 532527) (lf 532527)) (node (lf 999920078253801626) (lf 828759097586614280) (lf 999920078253801626) (lf 999920078253801626)) (lf 761917))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 954848888546983964) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 9150611981338590085174) (lf 14564270217) (lf 14564270217)) (node (lf 15504007363) (lf 1071984264059142156) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 3539301) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651596) (lf 8486484144393913319452) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178546321) (lf 9150548936441364922432) (lf 132505178546321) (lf 132505178546321)) (node (lf 130857723248842) (lf 7969930273233320935450) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 47830836371475) (lf 819749693805658123) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388627) (lf 1035945568885194792) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 9150666044325327929434) (lf 66526426882133) (lf 66526426882133)) (node (lf 13651122103079349665842) (lf 1044949474571059248) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85837127663781805736280084) (lf 963875882702389312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033730115) (lf 9150548925446248644652) (lf 5033730115) (lf 5033730115)) (node (lf 14832853149) (lf 6493920523659648335884) (lf 14832853149) (lf 14832853149)) (lf 3187075))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 819740897981153308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504387) (lf 1026930672914726970) (lf 14698504387) (lf 14698504387)) (node (lf 1062977070778040484) (lf 936849887495585812) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11879456909) (lf 3375481) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 963864884028997672) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 9150539933640156676168) (lf 14430150867) (lf 14430150867)) (node (lf 16175177901) (lf 1044949473497317408) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563860629) (lf 100059450884107) (lf 14563860629) (lf 14563860629)) (node (lf 135802102669479) (lf 1117019159478976552) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 936831193717538838) (lf 15101272279) (lf 15101272279)) (node (lf 974951) (lf 127558248497246) (lf 974951) (lf 974951))) (node (node (lf 990879889489035404) (lf 1035937872303685643) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6778593349) (lf 900819985864540214) (lf 6778593349) (lf 6778593349)) (node (lf 123710025195679) (lf 6272586616372495335436) (lf 123710025195679) (lf 123710025195679)) (lf 3178765))) (node (node (node (lf 1269899) (lf 3375445) (lf 1269899) (lf 1269899)) (node (lf 126456052375714) (lf 1026906483658801180) (lf 126456052375714) (lf 126456052375714)) (node (lf 12249124504285399777292) (lf 1026940568519524410) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 135805324288167) (lf 127555698081814) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082866342) (lf 116553870164008) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311307530437) (lf 8855419056655101018196) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856716849) (lf 1044931881579446308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14564139145) (lf 1080963973643681803) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 981879282807029804) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 5903588682303826657288) (lf 52232909840411) (lf 52232909840411)) (lf 1693419988264583256)) (node (node (lf 14966579355) (lf 1035945568885194763) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 8855301946572114755638) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 53332555735073) (lf 828753600296828940) (lf 53332555735073) (lf 53332555735073)) (lf 3211543)))) (node (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 1117018059967332363) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852041) (lf 9150548930943806783542) (lf 48933703852041) (lf 48933703852041)) (node (lf 9445746397715736690848) (lf 7969903243938975268876) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 385055) (lf 3277151) (lf 385055) (lf 385055)) (node (lf 783720904639398026) (lf 8265096193911231774748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192783) (lf 7896161332227578953792) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621465828) (lf 828759098794573850) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14295408787) (lf 100064886702120) (lf 14295408787) (lf 14295408787)) (node (lf 864788446912544912) (lf 1035937872303685672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804653084887) (lf 8855464093750886432854) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445818464107210014896) (lf 972878685991010346) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1286173) (lf 126453166161978) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7896161321232462676012) (lf 1581121) (lf 1581121)) (node (lf 6510321755) (lf 972878683709308936) (lf 6510321755) (lf 6510321755)) (lf 1941725))) (node (node (node (lf 11074084997) (lf 3506477) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 1080949679992406044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906181) (lf 954868679756480570) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 6272586620770541846548) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 8855446047466539712540) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823360086160) (lf 8855419045659984740416) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 130857051963562) (lf 8781650062872800903194) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10256777044239291965446) (lf 864785690750451723) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12349489316) (lf 1026940568519524392) (lf 12349489316) (lf 12349489316)) (node (lf 53332287332425) (lf 9150666047623862812768) (lf 53332287332425) (lf 53332287332425)) (node (lf 1859795) (lf 909834889216999492) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397525) (lf 1008911876090232839) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8855419034664868462636) (lf 15235326147) (lf 15235326147)) (node (lf 1008927827197329564) (lf 7674512144379207122956) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 7896026204447548293148) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436432397) (lf 963886874261880890) (lf 5436432397) (lf 5436432397)) (node (lf 1892455) (lf 7674755343157132083220) (lf 1892455) (lf 1892455))) (node (node (lf 14026940553) (lf 3473785) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 1035922479140667432) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 8265123239698251857992) (lf 14698602707) (lf 14698602707)) (node (lf 7584211023) (lf 8781623044573571514400) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416376969) (lf 900819990360948790) (lf 12416376969) (lf 12416376969)) (node (lf 1107986675685277862) (lf 7379517379178834346028) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709622493385) (lf 936836691275677728) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986798647) (lf 8191291225207982391364) (lf 7986798647) (lf 7986798647))) (node (node (lf 270367) (lf 1008922871206674439) (lf 270367) (lf 270367)) (node (lf 97926681115941660810297348) (lf 1008906378532044854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610245099679) (lf 7969687071156861091852) (lf 122610245099679) (lf 122610245099679)) (lf 3293453))) (node (node (node (lf 1946263557) (lf 3490133) (lf 1946263557) (lf 1946263557)) (node (lf 22542605918217) (lf 7379562406379015110684) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 1026943867054456890) (lf 6376005711) (lf 6376005711)) (node (lf 16577847527) (lf 8191327228716233981974) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 125351036928040) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 8855446078252865290324) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792527724592) (lf 828755801064947750) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 972878684649324680) (lf 105557411708939) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 3959775259) (lf 1080958476085575724) (lf 3959775259) (lf 3959775259)) (node (lf 12765561280206010400794) (lf 5903624711100845686792) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 141303956299961)) (node (node (lf 53328528793629) (lf 1117010364661170262) (lf 53328528793629) (lf 53328528793629)) (node (lf 15503794371) (lf 8043681236124437119030) (lf 15503794371) (lf 15503794371)) (node (lf 12986944728738600452128) (lf 7231889365801174908940) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326231))))))
set_option maxRecDepth 524288 in
private def p37962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5453547f3917e1fca887c0b9081944361d08204a21710c433c8412a21310ec25f5107a166082a422c8450149410e16f9042a20b01e417580baa207014405287e111ca1f2c02f8005208d440618d80baa0d30294834813aa1ff0bb405d50fd80c243ee846820aa1f30d344ac50f791f61e92414c34d105143d60568326a1e701ec24480e501751f9605287e50f9e017a3f5c7eb014943c6028813aa1df0e3c1024fbb8be63eea876c7cf10e543ae11690e98cf209d2873c7e10149411e8238266a1cb04c428350e387222b92870c719064d437e1ca8bdaa1bb2fbc1cd8c42a1b7014413f802f00b54366063828105b220a286bc3a1061d41d605a88caa0ab17cc256482980a241d4450882904ca00340029054a0eb01443e987fd20e921164228268a1ab0e445ee50d38e320c8a82cc0a520b2082a868c39b12fd433e8358804a0bf0044052905f0f7120de45088368fc71f8c052506186fe029483081889f7702942568fbb0fc143360168051018e068402e90cb8fde043a864c0d7063d431e8468204a18b014405f808300ba430e3e787daa18303bc09c429186fe0a4285fc59f09a2170c2bd50bd80e20a4285dd0a121730a1485bc82f11bd42863a390a0a16b0e2418083a2909723b442550b3a0d6206a858c36906c11f7e41b88a10fbd421603a80d7058a4212857c241068942b61768272a1571dd4854c79911b223b4475482f919a20ba853c4970bcd42960a883ae8f931f2443f50a385da232a262c4c50bf942863a78774a13f0dd419f489191da224284ec431097d236e46e88da8fd31fa4052509b82120d0243cc8ed10f142660918340a12f0dd41d747ef8fde239c3e65095891e02ea849c49b0bcd41f6069907ca07702a4057903a8dc701543f38827014a1b8c1355091852620ce052905f106520c64728830a11f00ec81c482591aa2092846c81b0f9f23543e7508b80a602948348140a1130344052484991f221223ecc8e70fb1421e32188d18e6e23444565085808a0222841c8232103239c4194845908a209283cc05520f141fe06182ad061941f603a803b011141ee3f280a4a0f308ac133507781de1f0a83ac05b000604e2839c03f1f9141c603d906f891202ea836d06901491f0e3e180a4a0d723543fc50698ff2211646a87e48f871f0c3f347c58f8a21123fac8e50fe91eee02987baa0a3016c81ec0a5207a1f2a403c8bf100d1fee21383f28f871f0c3fd813890434144410506783c604e2832c8e51041200e4738802a0c70294830c80320bf239c3f147b78f6e417640b8206a0b7033410280a520b340f440b419980ee06623dfc0a9063d1eee07780a50fc21f8c3f287b70f761efc40b88030ff2081c0c585c30275415e3fd88bf104d415609c805b20a71fd4828c8e50f95413e102810f209b2064825c8e70fdd234647c88d0a0931f144145047905202943e287e8a08b1f6c3df87f1021d067603b819ca08708ac132419d81fa0672820c30b207f0294421903d91ca1f8281dc0430111232e11682728f8f1f1c4654faf80823eba81cc0d300d140de03b819ca06b153c3c55033846e08e43a250318d261e1a3e4c7c911c140be0a58362a05b1d443b9502b842a075a814c1fb0765409e3ae850ea0230cbc1a045ff8f3217fc80888eaa04b1d9c1b6878aa0471d9c3d583710f15404e80985fc9fff1e9c7ff50219fb2009a80fc5fd0e961324453887b09e140761838bcca03708bc0228256a033135c806484791f2211a80bc379068140562fd901390f2404647688a4a01f135c2a8900d8b7a0494281500b86ea40260958340a00f1d942ae90058f56400e1bb878a90f7237443d488f91f2223a800c88f11f2235a7ffc68f0f0d3ff6070831e9ff71a6c3c34ff98a1e21dc440c8f9110123de18e831501751c0638087a0918b1e9437c88f711f223127fbc7731feb17ec262c8db11ba229a25dc4bb015a13127f9c6550f3e14027f8c74b0a6a13242774fef80960fe230ac3c10c293fb63d4878e9fd7103c3b4840c9fd322fc3fd4fe789223f962078fe38cd619d43a24fe183e6179a7efc0b3004d3f763a486471fb71e6445888dd11dd3f6611882330e893f5e3b48491081d3f56248840c9fa71ce439f852e9fa312340f985e29f9f1eac3c74fcd8ec61e327e5c33b0e89226e472889a9f9311140344fc78ad61e3a7e2c48d09853f0e05a82229f8303740344fbf888201a27dec0e1074a0c9a7ddc8e510e13ee608b8fb78492009a7dac2ef0de1185603d849108b1182630a860f0f41180e30486030f413ece29787691f613eae03d83bb1f553ec624584270bcb0ee420745e18bca02dc2f04fa789163e9a7d7c0df087a01a27d6c48b0866103a7d5c48908b13ea6245843308193e9e21984c29f4b13842718743067e3e8e12a824d004d3e863cc888f11f223a27cfc235053d3e763a387750c863e6e46c88af91da22ba7ccc2b31f2f1e6441e88cd11e13e563a1873b03ea0d827c9c59f0af53e4607d810503a112be25784b501753e3e47c88f69f1b1cec7c5c7a906e63e262b7878a9a3304140cb4ced99da33fc29b8d1899db14ec2a08cec8eef1d1c3aa87769f0f0e2c1c68b909f0b2a341c48a529f07136c26e80269f031b1c18286fe9eff08d4178827a9efb167c2e18f7b89a215e27bcc6c50b5211ba7bbc3050d8e0aca3b9c7470ee5) (ReplayFast.packedGroup 6 0x477a880c4d90b250c4e1899100a3ab16848ea51f3870a26728f8c131068947be36787a0a3d701bc039859d0b6616e48f551ed80de01cc2de85b723d7281c8ea89e8a3cf01cc03685b50b6e27a448b838b071a478423a8477138a2544511849d09420f7418c91e70e4d47a63178656a15342a43b951e793ae1a5c50b51e180e601b48f051e58572478e121892ca3c3129423a51df80de01b41c582030371477685f91d91125476e0fd83aea3b3236c3b944b9891a12e405d51d78f621e828eac4cb0afd474e039848510b9474603a80d50175473e1dc842908191cde33188bd0e6d45ce102917301054736023808aa39706b404151c98c6a1ada8e3c5bb03ad47162ee84df0b25470e0fa80fd0329187e2b686198c3e1e7430c51c1810645cc10351bf820606528dec0dd1f7f01047df50c78742077c86351bb83d20d3409c51b989be16cc2e98592a36f03dc0f781bf032946d612b8331068145a61dc852b22d145b6368916c888f00fc2238068a27f18f489f467b8cf619fc3a251b38aea17aa8d8c07503a946be2de87a0a35b0f141e18744a0c301c41709060906701c4170837f106520864108266a357415c09c5145808645121d4c3a90f4146a605c84c0a34f122c207517f81ae45fa8d2c22721b6208413251a3865e0cfa8d0c3230f5e0eba870c0e521c1467e24b8414a33b10ac207519b88fe21728ccc7d510ea12b28cbc043011941763fa905ca32b18bc32a519385de0c7a8c8c2ef0e120c8a38dc03b01151c4e38d87130f41463e171907aa31b02e425e517f808a45fa8c5c37f05c220044189187001a0a5a8c4c0430115461e1bf81e50311461636b82d0a3070b1c8c0c6bd0e820d028bfc2c5011945f6378917b8c6a1af28bcc6e9017545de36982d0a2eb03d40a751738fb220628b8c3bd07e945be2d68798a2db18bc35e516b8d9e1af28b4c4970819459e400818aa29f453c0874fc981be3f228b2c02b00b5458e245840ca2c317e4103515f8276415c135515d827600467f48010a2b7122c25e47158e2a1c443d0515981b20734045515787720fc28aac02507e5454e20f8060a2a33f6412b50b38be2143410390b30275453e3fa87eca29b217482e514b89da0442867c13b219e062a8a4c3b90829451e285865f0829179624c85e4a28b072406a808aa2871b4c166512789661c9a87ec6c3115543c61dc842b07e9439e022808ca1b3035404650d78fda043a822d045010543363e78060877f036404643bd877e0ef43a242c9808a0b2404650c583ce217282ac05b20a6419a823c19f01153f9e3d3878e9faf23bc45485fa9f7310e488e4f8781c612f27c2c86d11dd3de61bf829686cb1e14352435d86ba1cf41b247bb83ce1eea7bbc05121f923e602a9046908b015442246e385ce1b8a47acfd70a5d23ce1e08fe691e3049c7dc429180e20a42476c47f20a923ae16d90d691cf03b486648e580da431246ec1dd224d23560ee90f0919b077486c405f80a2017a02dc05100b50176028805c80c3014403046458e9219120c4c06f0311099602a8264852701c4149418b80de062a0c6c06f0319020e036808284d70154135426780aa099a134c05504d1050602981408277014c09d413d80a604f209fc053027d04e60298138918712947bc44f58e9613d2279c74b09e513c63a584f0852f01c414b445180e611423bac7470ee91de63a3877889df1d2c277429580e20a52460cf871f0922fe1c48f768c8f1d2432346418e921902321c7490c8522ee46e88ba910b2374442482d91ba20b2458c8dd116122ae47688ea90cf23b4433483991da20e2406c8ed10191ef646a87bc8fe323543f8485d91ca439a3dac8e50f69216e42e885a90832174420481590ba2052454c8ab1151225e4558896910f22ac443487f915621fa436c8ab10d9204e4558812917b233445e486b919a21aa430c8cd10c122ce46688b2917323e445c485190a2230a451c85111452236428888c90eb214443a48a19142230244fc8bf113d222e45f888a903b22fc40e47b991ce1ee242fc8e710bd207e473881e8f3323d43cc48ef91e61e62475c8eb0f3123a6474879891a723c43cc47c191de1e6239bc8d30e6d00463e080108f7b1ef400847b98f7200423dac7b50021431e0638051218d410e02a9042a0cf03bc0299066a217122c88550358eca40d27fdc7a71ff53e9e06f8fa688b301ec22c409180ea0242046c07501190a7e03c829e9f3f01e47cf408b80ea022a044c0750111023e03a808e9a3301dc68c419780ee065a0cac0770329066e03b819a9fff1d8c7ff4fd587823f527e0c03f1f8141ce06f9072a283206c10250c7a18e016a87ec5f9083e43f289fc63b004d20f6466883ca27b156489dc7650f0d44e616d80cd07420c2a89bc0ab0de11fe641a88d50ff243060f28055069a43027e8c60b1fa144d632883f2a267184c2615131855a091a897c5e70bd244b626f8598a2571b4c167512981c612fa844c79d0759218e42888629003239440047e180da030c156803501051ede0668073211217e43db87e0a24f03ac09c512583e202ea891c22d04ad448600c840ea23f005c856483390660a5a88ec03f00d1446e625839b17ed44661c88be48fcf10cc03440a58fce0292844c47d2111438e8718ae6a22f10e4034511581ca122c05d511381ca123405d511194ae)) (q (ReplayFast.packedGroup 6 0x11c470e84ff079601cc036847710de205477e89510da63c9277ec10900de01b477e838d24313c963d08473144e1ea43d58a0f138a477c90c4efd8376486270ec4ff08e6289c36086c512e7288c496c7a70f4111c61fc804b079604244eb807300da27a47f783f11f1a16b41dd86d1125a11c423b84a1244a283a496c06f00e621a4432887b111e3fc427a91d513ee14fc50391b9141d0fe64eb8973125a387436883ef87de00641fc4e1d925a275c4b989e92252283c29f8f8d08e6289c0368e1d24be1e843d38a23095612ec7134e1d93ae25cc4f49129141e14fc7c68473144e01cc3d087a7094212ec7b2492d93ae25cc4f483d513ae25cc4f49129141e24b429f8f8d08e6289c03680711c3a3c9416187a10f4e288c25584bb1eb924b64eb897313d244a4507853f0b4e3e343a58473144e01cc0388951125a285c1ec86cb1dfa3d6c79286ad0f421eac3d389c514460e2418284ab23c7234c3e386fe9dfb49844968a1713ae25cc4f49129141e254429f91e300da37cc02383f8925b275c4b989e92252283c4a8853f1f1a1b4492d862f125a3bf49308654925b11cc513806d00e21a54511892d09561b1c18186ff056a20e44635261809a275c4b989e92252283c29f807300da0fc425083bb1c3e0efc7b24efd80e601b46f98efd0cba497e023925d87760fc292dc24123d209042398a27068e1e0c3d052598d2a47a2894c9d712e627a47c68473144e1ea489487a0a4ab1d0432d522f90fe23ba894c9d712e627a47c6807300de48bc8ea8a070b5a11cc51387a900da1b041ea847710d221ec7f886cf13ee174c8dc86170c36122489451f3a3e6234a922c7a90f4148be4b989e91f1a1d2c2d6889708e6289c3d487a10d821b4c91788eea43f0f648f6d24b142d3e362398a270f3a16747c68a0f23d6224c43d83d51fe227dc3b283790f153e362ce879d08e6289c039806d1f1a47b448b84a107aa11c4434886f10f620547f891df13ee271490bc76520053e362ce807300da225443584a107aa11c24b9c473144e01bc039806d23b2281c4b9879f0b3a16e450784a1242a2254435847508e21b2436283cb142e288c31786950ca925ce8ec8a070a06135c92689f7112217344528f8d12e6283c2cf91e7894217ea4b9c73b08e625cc5134f8d8e7611cc5138539141e25ce3d48f8d0f1625cc1bd921ea3b316d426c850288e711cc39ac8d9214111ce8ec8a170d9211cc39a8a0f0f5a22448f591ee8e6b16a423986cf0e6a1d1c45587a10f5e491239ac89110ce1d1c03780730f3a167439a88aa88e7224443391d9142e1d1c037807314461b0c239879f0f3a16748f588ab141e1cd68f3921688e7288c44888670e6a01cc2398a0f24aa27a4926850724af0f2c4615255a3b2285c36188670b4e4782929c879115e190439884ee88e7476450b8a230d86219c39a807300da11cc4f492518b5a493e1ee847688e72244433807300da493428385030796157c23984a313ad49360378073098e136426b8a0713ee16062e68580a4971b443d0520989b2141a8ecc6d123b2283c92585b12411492e85088d91122476450791eb11b61d1c91287c10f421ec4922c9c507062672903c2510689476685088d91122219c39a91d913d21b4492283cb07aa275c90386c5144618bc924c6970ca9481e1ea89d70b4e01cc036847523c2288c34b9206a48f0dd41a352458e6a428446c8867112247644f485a70da201cc0368471118611dc2508a230d9a275c34b89510c5e490e1288656a3b301bc039806d0b52476490a8a070b6a141c1e583e713ae1284238524190ce229291fc76d06c148f626b8504a477171c29d85fca4730f9c28452378f5a12cc310523589ae140a918c32f06851cd639a9231246716b44f452318e6a48ae09892298b62245a39ac10900de01b491487950e6a06ec91952058eda052c1b0473590162124914879500de01c439a8a0700e6223c902857ea45348a40919213a426245a914c735140e04243a3806f00e601b447488ef111e204c8ea81bb2455489e1c692328e6b48a49138735141e16cc08492310f421ec44e2838b2467048c48b52318e8e23bc409806f00da06ec904c91724122672914d2270e9e1d1c91490aaa45b236c3ba5229a44e48a4436922ca45f47cc4a8522d80e601b436886d3142e254423b838d07ba48ae48b813113d148a63a788e10ee9489e3608735141e16cc912c6c51446488e3d687a0a44318bc35b521f872a2712904c39b12e60e444e2836924031ec410d83ae8e6b0424904812b13d21504039806d24022364425886710f213c439a921f0f2a11d290fc06f00e2480a900c12b240227a290ed20d140e131c26f84f113ee21e42e3921b914a17ea7f9c3e71fe54826904812b13d148660928916a42f281c90ac5c50af947660378073098e13642bf8a06914f47644535209821215049068a070e9e01bc0369209122e1dcc46c880d0376484e1c3899ca4231d3c43f920f91c21dca906c06f00e647542658893241721ec27852098a8204243a7806f00e216dc4ce877311b2212c43c84f10e6a0e441c089c5070a254436987a10f5e12945115207879612941ee8a23142e1b548ca52058e6a480e1c0899ca40315043bc51ff91b21dca8fec7af0f4147ee25286c508e947e63968640a3ef04bc28351f58c6618c401351df8b56) (q (ReplayFast.packedGroup 6 0x88452f4c5993d22f7a1a5c4c9049209dc128824106f2297c110815115fa31fc1308791069639ba533c7ab13d22de252fc7ab075d289e36e8f1292e71eac1bc8973075d288e33188b9115925ce095873d141e06c408487650f2e07ec110897314e229bc53a84c90a66171c80984f092e71cf40958a0f0ece25cc1cd8a5c942f22bc32149738e7a0de419f8a0f0ece1d943a689730736297a4b9c4c9070a09041cd8a4104a229941be87918f2a1e4430ec625210d06c63b387630e7a06c41c38a0f0736299a0d8c763036204ac63341b18e7a405c0d8876518e213243b38be30f2e0424278887d10f221ac452861d072a31243d592190f2e07ec11085fd190118763b28c710e761e5c3ca85c10b9a171c63c8c810b6616542c987a9236e112c30d861d0ad6127462c83d508dd06c60d88c8d0e7a25cc53c8a0f86f242624b9c1b1191a0e2c62487ab06ee25cc64089e984420eba0d8c73d0ee227a463385370a8231c4640876d141e29e41c5838d18922df41ba82210f620cfc1d982510632421434f8e1903623b42507cbe302460d041ba8395189127a6298873b13d2403453c49e98e7a27a24b9c73d12e632342a0853b18ce31c48078a7913d30e2c8058c4892e714c43b28c710a66319c095897293af1eac3d0499d8b721e824b9c73d0e760d0428183770b7a31241c58a7892a316e48eb49178b721402442c7670d2a1e9c3c4447389be1652238c0f703290fe62398a27110a275c1fc87a912a211c450743f9910a267450b8a2312a23d74409806d12e6245c03781b903f6225c1fc8471141e47ac91b499d9eba204c0368973122e01bc0dc81fb112e25441fc8471141e47ac91b8fca92a3221c2398a2712a2283c2b4855d133a27a250bc885112e21b44098f5d12e6245c037807300da06e40fd8a1708e2283c8f58621093a11d2238c81308e1285e7ae888510da3d6c4a8c4730ade289a442cf5d12a227a43a5888513ae23ba442c95113d211cc513888507f2285c79287a71f971b145114f2588e6289c894878e942f11cc51386990d36285c3618a2288e33d744b9891708e6289c037806d0376042423889c58e7a405a442c473144e3c943ca8f5d12e6245c2398a2700de01b444291df03722714503c1fb13ef1eac90c488588e6289c40788850aba26764fb85c7099226724a8c473144e15a4503895108e6289c1fc86c90d8a285c511862f0d2a0f9c32a4a079eba275c477884f140d3d764b99228940f275c03780710e56480a4ebc973242525464b989170d821b4450b87490b6223bc369838d12a125ce4eb913d0d823f2c50b87491eba283c2398a270f5225cc50385a30da623bc4a883892449275e89e86c11eba283c2dd89d712e6281c037807300da21b444b91d513d2493428083cb0b4611da8f9c5bb248944f67ae8a0f0b7611cc9228a269f973d7450785bb08e6289c3d4924a9ebb275c1fc8973140e11cc513806f00e6167c90a8893112a21ec4358f5d13d2132c7e591f3142e1a6489e87a7144618bc92b8654a27b11cc51383f90d3244f43c389f70e7214cc32a83cb09dd47ce4b98a070b3e01cc0379215112a21ac7ae89e900da47b6364924e9f971b0436791e114453d76039806f12e6281c2cf9215112a21ac4eb85bd02623d727c6c5010e7e19527aec3f900e601b428492390796285c3648476933b14c44ce49d792e6281c2398a2713ae3c962b78a0e93af14c42398a2700de01cc2cf85c5242a224c44285690aba27a44fb84cb133b1d642874973824611cc5138973133a283c2d389e90ad247624cec97308e6289c792923292e716dc2398a2712e6288c3d391ee92e716dc4ce89730f412676360899d13ae3d6e8f08a0e93af26744eb4f258ac247624ebc6c108e6289c039806d0da2285c23a847709460f744eb89e90ad647624cec6c110d61b4450b86d30e9247cc4a8497388e6289c3d589c507222672437c48901b21302238c473144e477c80289c487f311cc51389d707f20424238886f0f361ea43d38a0f144612ac4b989e90b4e14fc90e8f25114a21e427884f509920f644fb8a170c5e1d947e5865a9e4b11cc513886f0f52283c4b989e90b4e0fe408489d70a7e483450387a7144612ac90e87ab138a1e7403686010bf6080c2e089170b2a164c0e28e2709123bf61e0840e92e7275c2398a2710de1ea450787a7144612ac3ce84710a02136426b924d140e27dc448859f0b8a14e490d486f87f204244eb806f00e601b47928a0f10de16747c689e90b7a16d448b8a070942485444a889910d6205423a8795037521be2388473144e21bc4a8897313d2140439d87870f421b6436b86a092e73c94507886f12a211c44eb853f0f421b6436b84bb142e288c1eb84a31eb921be7ad847112e627a443791ec92e73d6c7928a0f07f204244eb8973243e3bf27add22707f13c962398a271eb62544792838d0712245c912c9c5043648661bb83aea3cb1b643d04f5b93ae3d6c7f7c6d30f413c964eb8f5b08e211cc5138fef142e1d24365886f13d216b41ec9129245e3c92437c501249a225441e886ea25311cc1bc8a269fdf275c7ad924a9ecb1d2c2d688d29eb716e47c689e892e73e342398a270d821b1c4b94f259fe21e2c3b289f69dfb1d2c2d3853f245e13d2437c6cb00da01c48f2447187f211c4915886e9c3b1b54393486f87f2) (ReplayFast.packedGroup 6 0x15440408ddea59f16ac2988081037606e408492cd83f605f2963c6bd0d7e1b3c37852b18b5639341c287470a824b2496387550ee6236445586cb25614b1e2a085ab0e8e4b1a965c6e70e3d4b2603d807922d94b1e0db92c591564b0e46c87789c9b0e6c49c4e419c9a39040d18db8929b01ec03c86c922da253294dc07500f21b6494d52c18abe140295fc07500f20c6490b52bd80ea01dc95dc5bd0262075210dc07500ee086a95cc7550ee94ade03d80790d9645b44cd52b58b72152c91a52b39c92068c6d852b1873625c2957c7550ea225d2956c6cd21514a5e05980af00f601dc94b85e90b2d42ae3a390aa843716ec10d81d2a557132c27852a989e2132c4b34eab80f601dc2da8eaaa50f085c0e75181842e074a755c4d90b3119a6334874482ab4a1c4888155250e006c057814f255246042ae8eaaa5531eac7555181a50e02bc00d814f02aa4602953c8d30f8e1be290bc6d7059d460690b8eab873625f248fc8d3116619020aaceab250e46040aa8e59070e16743cf839b0e8e01ec03c8939123e06dc46988b322da1af431a897112ea090c7ad4eab82aa4a1c9538eab12214a9e0aa879f22fb01e405980b100f645f2952c2cf254302c40538326a53709441684eab8f3e01d403c8319059d05568c0928702aa39661cd890482ab4a1c0aa815702c639640ae92a49cb3006c057814f252e39649434155a50e0554057801b029e4a5c72cc39b12cd0556943815512230e6c9504155815e006c0a78155246a460494389110f62088430d85c107361d1c4828961070e16940c384cb253615ec2a1889712be23bc91b86c512f12446057801b029e055491a9181250e01d403b92a702b624441cd92991cb12446488890d0a823aaa953c0af0036053c0aa923523024a1c1cd89052532061c94dc07500ee4a6c72352a5830e4a8e03a80771d1237640d68e40a53f3f041d9529b9d1a06b46ef495d84561ed20dbc07b00f21b2c94f4155a53605440aa87a1075e1b0409580af0036053c94b92a302a204243a39181250e0e6c482896112ba0e1c2d28187099623bc4098897036e15ec10185c10c3625aa951d2a512cd4a6e94d92a2a54b0e544de52a3a50e0e6c4b587b125430e444ae529b803602bc084814f252e4604943812b073624144b089670b56061c265854109e221dc44785c50af54a5e03d80772259460694b929b23014a2610b9288a53f45b44b8529d842e0eba94dc07500ee1e7c0e9815103a9460603d80790246460294cc9610a8225aa755c07900ee3aac1bf8f1ea52f01d403b815b02aa073a944c123039d1f263e484f0a50f4a1c4848123250e242403a8077039e056c03a807703aa1e7c9448340a5171d943c5528980f601e43a086bca50f4a2c9439297251205741d75289a50e4a2494bc0b3016201ec03c879b0f5e45f68be86baa52b02c40538322a5271f1c469520ba4161f02948d22f09dd4a3e3a390a8a5132564057801b029e4a2c943928d134e1d5403a8077075e08840a889971cb216ac94481ab835636e40d48dd8835706d40d58e40a51b1d942ae87ab0f154a2e4ac8375072a26026f6c1a71bd94a263a385450a8226144c4923d07ce266c36490aaa50f26041ca89589cb3396475581a71c294a16178823504e94a0e8298138a50349fc11690ad0ed60cbc1a0815106c149fe1769274a4fb011c046527b96560f5c58c5279847608f43a2527780e20b5c3f45275845a09d2939c5e901521302303c6070bd149c607284c0a33b0ee48ce526f81c20e9418f526d81de41a2935c07309062172934c127068d499e06b82bf01194996070926383e602ea930c4990825496e38c9257891612fa927c2eb057a4936117829ea4971b0c7ad52338c8e3e6c3ba522b88be116c6dd52298df6489e3e388dea44b116435f488d8a9222343ea50bd81c603546df47df854a020c3ef90bca43f078c0778188a187430c041521d915223ba90dc0cb08fa41a28a5c03922951fbe20e84ed0fde0172909c0eb01de36b23f7c7ef022148360819036a4071bdc2768ba8a0d3014c83451eb809a009a89ec63722531dac3a2508785ae08a41518292a0db02e40568275002e01a2187c6f7061d407e291901383ea03f40a74fcb892e104a77ec4911df931ce0ee906d027d297e17683228653152c2a983f086430ca4055832083631cf40d8901692e73e3c3d2479186f6297a3a6c56f1fd90d2e2e391db12e506c60d887670eca1d3439e8379141e04ac19f8241069631cc1c18387070a2a0452c8a83148a0cb426482510f222a22639d11104821e541c5838d17aa2dbc1288af3188e09843128f5b115a22e43324a6794de0e2c61f49738f2e14cc80f434b8e7a0de419f812b036204243b287970e9a1eac4b9838d070e0d2c5338c7316ea14cc2e38f5d98b221e41d788a503f617f2639c74d0eca06c41bc812b0e7a0cfc3d58973071a0e1c1a58a6704821d9c3b1824904a209dc1d682f906321eac0848795075e05a46398f5b17c231bc2998f0d04c22bfa7adc6250c8531ce3cb8795116a22bc43f88c718b231cc792c6dd0df53166264853309e1299e120879518be2dcc12885c718ca189432188ad1f1e1e9436e83ad063231a21a5c973070e1eac1bc812b069627a4631434b8e9a1d9c0d883790e7a0cfc3d58973070e0e345338c590ec61d941a58c6d14bf)))) (q (q (ReplayFast.packedGroup 6 0x94492a833ea56f005c13952afa0a604fa951c73f0e8608fa94ec5b703ad4a3611382e704cd4a2600c801f004a3e0c28252879fbe103a92ec499081d48be31a86bea32f0eec22c517b85ba030c83d458d8b1a40da404d03304e51f7e1bf82a510120624001800d0fbd20264048807106e1f741488005010543e62bb818c8fbf0b5c3ef50bf87921d127c2c58f0c291c9616f826a8e431c843cd87249ebf07142384e6d83c603bc0d090ce9c9b1abc3a24dcb84ea007405d4a2991b222bc3204a258eda1d124fdc6c913f5287626d83f294330dac80849fb87ae19024f5c79f03a6465c0e849a38c5a39324cfc86d1169266e32b8655009a49724c6c62f05321ae24bac8d310d611e208fc333023e0d124b8c59f0b8a15e24b0c5a91f0a230a4afc3e307d6009a49ac6cb0712090c18082ba9257158c8ec4923808e0242484c07b00f245ea39bc375021a06ac49187370f5624ac4ba893512e2242431286c324961904120833f0e7a0f5c1ee878b12be15944b0490986ea04340d589230e6e24ac49a89710d8624243d588af118e0dd44c4c3ad12f30be437d4935a5360432495c39b03551cde3d592bf00f601e44bc8931144a0cb4130875f253628743a486250da6396435d821b0f161b6c35085590aca1cdc4fd84c913d5248e08692bf12464a6c34f492381620074139810d257e0dd449589791262248c512492b821a01ec03a8079126a26248b686d30d7a24ac16782d10d76188c36182f904821b6c37d897d0c852626957810d13121dd446c88af00f601d403c916d0da61af450c82d10c461b0c1208642931302c400e8273021a0dd403d8079124645b44c486c312e12626484807b00ea01e48b686d312e20b3c16882f904821bec925897d91622322484c07b00f21b6c4844935816200741398375145225f449a892384c23c42484c6d30d750aae3b1821b8f561e220d5c10d257e268c10d895906ea06ac084812b13124a6c4cd86c30556269c3d58791251a265c4c68c5910fa22cc3e389090482191c92583d9133e26143b186930f11242603a807905960be4227c4a50dfd0aae94d899b131201d403c844f048245da0d5c10d257e268c10d895906ea01d403b8341068e0aac39e824104a224244cd86c3124626444d38755035642aa4c8c7ab0ad21e2a491c10d257e268c4cd86c30556242410d895906ea02cc0538075003e004c4c4844f134e1eac3c8878b132e15c44c283f5098612ac1ec8e5d1c1e06d47ee444f8d861d541ee9232855701d403b9286821b043422789a71b960dd44ac87550eea086c3a3893d256e236445589a3127a02c4053807500f2248c19183031c0e0aac78b421b9ebe265c10d89090b4a16bc4c848219042017a6e5c375021a113c4d3874712b224f495b8e6d1b96265c95c8f5f11b222ac03a80791e420aac70c4dcb821a2564058801d04e60dd449e815500ea086c48480811b960d346fb4f5f8b4e167c4c8c9891d562642779cf211c320a947984e6d86ea043449e895902aa02c4009801d04e6248c7798261133e1a244cd8257048643e47364ef3927a01ec03a801300f2007477f8df71e120a941538f011dca1c6412b86511e163b8e22d8f06889f043449e895906ea004c00e87ab089e1e4472c87891de6267c7af8ef3133e01ec03c916d1336268c49e80b1014e004c00e89230646095c181824304c23b8a7afc6951336095c491824304c23b92779c997127a02cc05880a700260074349868f0d16248c4c289a30646130c4cd82570606090c2558ef29cb302cc058807b00f21ce43b192c69c9b1a3432a4dc98f5e0eb24b5c6570e820cfa4b3c2ad1bf9258e12186469273128c37c490186ea1eac94e45e38ec61e22086c39b0219113e058801d04e506de2528fd6821b04341ba807b00ee25f449c8385036e113c4b585e312ce3aac4b0874b0b4e23bc43f900712c6240462c85c10212166c482c743068124060db83850b4e1d2c477887f00ea01dc29984c91ab607ec2788109039e24140d092a28bc701d403b8901120a4aec2f14d5ba43a17f22f1c901120a25ac2cf8939036e0e143d5807500ee25843a5928d12c6178c0ea8109245e31622f1c96b12c6170c2ba80b3015e178c4b080a7003e004c3cf8d5b0f1615c44af84bd07e212841ea8f5e9ab701ec03c87390d7924060c3928d12d6167c2ba8939036e0e1405980af00ee178c4b190bf0b86225c6ad88ee889f04344be8375089e086c4828187259e24e2303c5552515113e3d58375016602bc03d807712ce16cc8dc85970b321cec3c58607075d04361ba815500f61d1c72683851cb24a241cd81b7120a25ac96889610b5e04344b391b912c60a3e3a98537215104364b085af036e24041c2874700ea01ac03c8077030e1e644748815111e4754040844f1bae37240dd81b9051e0434085801111b94b467558967030e4b3e03a807701023762958c22107654ab63d8837513d14aa63988347021213ca94cc87f09dd460636a87a09cb3393403a807725624a6472c85bd230139669588e58a5334a2494c890d0b4e15043aa83850e8e4ab2944c07500ee4a2294cc5ed070a1d1c03a8077036e241495e929912c2169c477887f042e074c0e785b702124aa2958ce4d070a1d1c1ba81550b564ac41cd81b712c21e644748eab102a223c4b38187217e258c967807500ee) (q (ReplayFast.packedGroup 6 0x50c610a81d701a605eaa17c7550ea62fb2a16c0b9015a0c8a826c111209a081a0dbc5a9036d41de0299076a85716f409285670a1150a691490a0a84f1b7437c54258d0e508e24c840ca843171c29d8972a83f07ec0e8541d8ae23f321d1c85307454ece2e293b2a83730a41ca8cc0a8331dac31c87449a5b17342e28d1a9583506469685a5158150662cf85ab1575505e2d485a3197150562d18d26a827167c51c5411950a167c5434d158b9a34527cdcf9b0ee5503e02583f2a81b1b5431686890ca9502e3b48744a81316c42d48ac0a80f159c28154018b525002a02c5a90b622a1aa01c5b1147550062d88abca65f1dac99753ff8b6a136402680490a0d4ff667d8ba326ca2ca29c2c6d727094fee38e93f9a6461c827facff50ef14fde36588aaa5334a6445a53b5a76a1dca9fac6c907ba4a4242ac8b110a94fce1ee9252a7e31e9c34d878ea7df150461553ed8eca1d129f5c4b30c3d4fa62b8878ea7cf171c3d253e58c4a1d447ce53e38a822a5289dc55d22754a463a59290a7c31db40a5852ea7bf1a3c3c453dd8ad63fea9edc7510ee94f6624e86db0e454f5e0228090a17f0f1c85f53d58a6e150468a53d381ca0c7a9e8c4b30e394f3e7cb82b8a79b0204477886d08ed4f2e32d86570d2e0fc29e4c5ad0b6216a454f53c7808a022a9e2c5b1154d4f0e2d88a80a7833e6c3bc52c3a4a64b0a9dfc62d0d12195a9dec489092a1c8a9ddc6c914514ee669e85331a41356e2e38d5aa76f0e546044aab8a6e2aaa7edcfdb0c854ed646c88911ef9229e45385fca767171c68750a98ea642a29d8c0df00d14ebe36192c4a75b06140e953ab85f20e8a9d4c20d01754e9e27993a590fe22d21e4c3c9077619529d1c23d045e195a9d0d39b260f4c1c47e539f83ea03f40cb539d81c6130a97dc68b25f54e6e3ab86dd0f494e6692586fb04fa198a9cbc0e5064d3b1e7958ec70be63cba90cc20f2431333629d854519994e562658970a003132c4b8874f20014e4e2718744a723173468b5001a0021dd28bad17503014e3e641924b19014e3618b82d2a7170e4464553898d261a1a9c3c1ef01754e1618c9328a70722ac39a4c7380a631ca9c0c20324392a6629f854115314dfe3a790aaa6fb0c1c8f1537b85d60c9a66ec53f0a8214cc66e537983de088a854c53b21511f7e16d87dea38303048e050b383c242ca830c1e520c120ce0f288329eef032c7bb535f80724d7a99fc0cb267d4bfe06692fea5ef1d5c97b517b80da45ea187c0d1061d4dde0638206a4e71234939535b81c24d6a289c7530a254bf607692fca1f3079c87c525b81ca496a869c0e521a5472e01991ca8b0313442c052158b3e48528f0c6c523c1449e3d6912685230b8414848ed819e23b2475c0cd11d5239601588e4a58316e4960535d846e4d7299bc04d266d43960fb90e4a6eb07dc98753738f5e4b724c6c6d3131926461bd899094bf037452f4c598b4e316292cc6d524b1237602988dca22f037488b4fc78f523f1a910c6d1244116360fb858ca63719b498d46078f52181a9b8c1231431456602191589f3f0bc47cf536f89360bcc05d536d892e14748e7536b894a17ea9b4c6d30da2252a9b3c55f09b2245a9b2c2430d963d6a9b1c2ed04f14d8612186cb050e3d6c457882aa6bf13b4089535d86a209da9adc3a504454d661168276a6af1b0c32053558c5e1b4432b5353a0a601729a8c02d218d45d68ba8182a69f0364047534d854644e2392c22b0e49299e5338383070e2a029a5c383070e2a0a984c6cd1741144e29b84c90a2537b69848ded1d194d262dc8502a68f03940708618a68b1db43b58410a68703741934d0b87ba342a861c02b21854d064be86fa8b1b04142c6533f883e17e4256533da0ae04fa81cc03b088a40e299dc22705ca099299cc0d30e354cde15e8651266b08bc12b533389b21652998c1f708e14cbe3a283bd265b18e401349738e9e25ca995c3b922c54ca63d78722a64f19c492e50c3817e430c02d50e589264392992c7a706f21e22991c31f0dae0c9a990c5bb263f1eb4976531d805a032402d4a238c4a492c36e8a22a6371ce439f903326330bb413a531780de03bc0f1905ea62b1b243204a298ea218945148774a6271b247ce52ff835a4bfa988c5a1099613ba90ed21d0c014c3e2c78196a61b07740669068a6171ebc1d85173835a03048b95309835a06846ef530791b64282308c3a30c0222a442c460d8c2218343d05305821205fa981cfab260347641f852ff855a020a907c7530a1f143c443920e86cf1db41b352fd8066069c08852fb8c5a19523ffc5d111461ffa97cc17503ad4bde36e8660a5eb1d4c3b952f3869a0992978c22b11f141e616f9078a34b09fc8d252ef869a2332976c6d70f414aae2d092aa92e71dcc4b988d69b3718b432b4d959b363652975c6a70d4a18b432d52e98c4a1902973c2e510514b963a787a4a5c70d341728c72a4db0d3409f50e58b1e179a6c1c55107e135fe2de90e49afb078c9364d778b6a1e826bacd751afe35cc0d18d7c9aeb35d46bb81a71b0535d60d681a11ae94b8636a8654a5bf1b2c4b150278992409a96ec31907654b6e3b3837104354b6626484eea5af0c1c1d14d9984fa09fc6cc52d584361cf43d583af02d2405a6cdc27d1b354b4e15e831ea5a316dc3d052cf850209fc77852bb8db2) (ReplayFast.packedGroup 6 0x40ae03d95449ddb18bc36a8eed0cae266ca9c4f19824640aa776c6d527961e843828e099dfa48826f9cdf31e3238241538ef49be737cc15182ad1c0537ce6f982a51dd9557e1ca839116b544b689685972abb12342f4555b8b4e1802aacc6570cba1d04a2d83f0aaaf52e47ea54d183225342512c4df14495556a5c840caaa70bac17786b8aaa318bc36a93bf0dce553e92786b8aa8f266c910554385d60a7a9e5c5bd0b6e1e74aa5954727961854a9c53cb8c5e1b549e595430cb551be054946eaa9b013432a52cb8daa1a2496547bf816a1efaaa3d5470c5e1b5432d86570e12488435c83bb05d61164056831eaa97085caa4c7af212d551e92786d50c5e54e435c8709133555161dd8026aa870eec9de8458aa830dd4a755525aa4a31542a18c62aa4b1504a9253cba4421b54317951b002e00949e5553f9652098467e553d81d604eaa9dc31905a554de1e38458aa6b141c39f84db09ba3e8c32d52438c5e490a668ccd10a8a54b2a36d46d2a6d549e1c49526a8db5474a364f2d9b3e3cb41408f0ca95302a4a544ea3838207140c14e8d9d460e84746535185024d42a7dc497081d5316a9d80452a6a5314a7d940d011a02b4207553ba9f61b5432d874128e154e631786d524421af4117951aaa6f0cbc5124f399db60e8479c5535804a531400c94fb281a0234055829f1dfa45b2a62d4c50e820944a3854c58daa53eca625533831e1652a96cbfb1802150460355059f465454a9654fba9f61a24a828bc924fa035c3738720aa0b5414a7d55318ed6543c3a255058daa09449df54dfa9be5412a97d5150e8954b608d8340aa570e445eb55298d9a0aeaa71c3b92a29438ea8590e2a59f1b54a8d92209b17538c6c592cf1dc9549e18082b0aa4b1514627552399560e446354c6198c20e44650552186c604043a2551faa1e0d7aa8ec76d2725546e35e86eb053d546632b87410c6218cc1a295178236009aa8ac3310666009aa89c7472589543e19a950e9793011c1df4b9d973a2f2429f8baaaa2307e40c054f989be5352a71d4f929c5490e92186b89ee73dd43d18f72aa1f0cdc013550d891a12f2a85c39507362bcaa84c2f504e9541e2d49502aa0b31341cd8bf8aa07128430054fba9f60f948078410aa030f9409294fca9ff05741ae54fd823e0d141988026a9f7011c8ab54f9850609f46c854f782620d1aa7acda11e6253ce1408f10a9e31db427183370e8953be1289258823b16f47c18027023a140a911c5bb244508360eb81d5041a40daa76c25105a540be3b6902ea9d7048c1a354e98e860d7a86fc39121bd50cea198c1299bb15045ec4c97992e3274655853f1989325e66e85430a82325aa73c2190c3153962a18c50a9c73c049678d96a9c3072c3d054df872a0e445f354dd97d60e6c61f54db83ee02eaa6cc0f901f61d123adc74f0eb54be62de92f90a054ea60f985e8842b08549d454d78f3a0742a6ac5b70b25532e1b9835ea48718bc36994cb2485534e49685b708b1532e3698251059a1c24a654833845620caa67c4a3299d35a66b491e2a9a3139c2ca54cf8d8a478aa66c6c5251d532e16882cd010a53261778326a98f1b1485554c584a2196a983d30725c9530e4188816a98316ec8eb54bf85d60c8aa5ec49d03f61882a5dcc910a7a327aa5cc7690d0d52de809817aa96b404c0e850c3855a430aa59c73b0a0152c61dc84109a27132c2648d12a95f1dac34354ad8ada48daa55c2190c414f763b393dc8af715ec4745483a9060aea3adc7590eb6307a818c7630f5215ac81854a9815a17aaa53c3d725bd52962d68cfaa94716f428154a18a7633a2854c74721514cb63b487450c6f18dc996549fa832009aa4ec02504ad4f069e08642a93714ec2a08b9ea3bb14ec8ee54998a9a48d286bc7b521ad525e270913c8f931f243bc54958502431a44fc0a5113e1742a49c36d0d263f32a48c39518413fee2b88ffaa91f22c492553df8f4e1d9c1b693dea91b1d942ac8ffaa917012489154898ab21e32a43c1250ad2140aa42c2b92907210445b536184c24d82331c2610cc5520609881d6a4830094274446fa48211baa3fcb8904862c32a3ed1ad082951ee9d28646a8f3042429884f0a8ef128c23754759f82195aa39c0ad0bd151c60918344a3bb1d4c8ee546f816e12f2a36c4e11f4551ae05b84c0a8d30c141818b08a8cf0c1c5c154358d8e1b74a1a5465860a0c0c586546386ea4262a2cc69928b1518618186faa5d70f2c975545f89c21d12a2ec36d202115ee447857aa8b704b412a8344a02b0f54250853f202a4c42a2cc57106f70dec7e754578b8e4e6aa2ac30715b1514e86c804703a951461838adea89f0dcc3c6544d860a1beaa25c3eb0cb151261828303161d43de45590f6a88f0f547f8502da84e489c816544591be22f4331541f830a507a924c6d52491510e17a8272a88318b432c543f8daa4efaa1ec6d50cb933c62d68cf0a87721ac43e543987aa4c4286cc1d121b207521b3c14b06cd50de00b802507e133c62d485a319e144a63169128981f1d543a88c0ea86b0c0ca1442b386060acaa19cc310a7e301a673c1511f6533766518545192133466058543180133366688cdd199a50ca668ccd1286e50d2668cce71a0214f466854378a6e150c66d543599c214d468d543399de14e466b51b180ee46c290dc0732435))) (q (ReplayFast.packedGroup 6 0x1e49174e4980ea01e490b4e3ba56638ea6f2cde51d06069c7244de7834e379a9c0c5ab270159d62d98598a7f702c405393faa58f02cc058807b00f24b1ab39c1a3040d59c600f801307e559be27e83f4acdb137c2cd566b8e7a0cfab34c6d712595046a0885ab0b4a32e2b33c5a90b6229d2b32c2d101ae022ab31c38d0b5622aab30c6170f3e1c72b2fc6c30df5154e2a985d30c2d5976361928eacb74afc0865659844215cab2bc0eb03d604ea919c6c32465267e3648479133e191ab2ac0d92ca7122425f565185b2099ab27c7cb00b559360f4953cac97189448f56498196561225bc4b70e4d591e847817aa07f034481f56458a5e153492e5643a972101435356418da658fe31a86b88cc71d7c331563dabc24d8c38f563b86da2212916cf11069a39da426d22d109958e604282d2ac6f128c8f156358a3a3f52b19d4d9004d494e92991fea2ab005c8aa563180860242b17c331067d58b6190962b8db209446cd56298db2195ab13c4a30dfd5476a8e8026a65f0f542d686c925853c1624d849323913ba6a87932e9b2b137ca9b4d8f9dd236546c74ee99dd20a0413f8ef69dd33ba41418f04ac4b2b541838ba8841317cc104562380a2032416b80a4a5cb171497256218ea6170c7fb561b835a00cc06086cd0105413607581dd2099540601d9500aac301141df4ff9a5b213247fc4e898c6a55826f4d61b1d1237a2123c823103e091ab0fc5bd0a0d587637391c8aaeb01e41799574ac3706b46f44dd5835a06846ea54e98e7653a274dc07100de3a6a5facc4907362fd2b0cc48b0825585e77d8f3104fa3c42728c74b0b5e22aa71ece3d1b65392e6e08e470346394271ece3d0346392a6f4cde903423762744c1a71d11489e91386fe9bf70a046fd55ff805e57fab0ac02f00b9584e1409582ac2300ac041560f81de04eab06c0ef0315582e377829d0d7149e693c829eac13124c2c79196ac0f1fc408a56058926465ab01c2350ce609d2b00c5d101d215d40cb55ff8506016aafec427265557ee015805cabf302a405b84beabef04040a755f580e201bc6eb503f85ba40fc187510783ba441c09c55f38da647caaf8c7a90c4145860679160abdf18b43458656abdb08d41788272abd703741768326abd312441e08414abcf448caf2c32f06d201241a0446988d20aea1b2c43f06c9578e24384810bf5568e36895a2abb31e6c166434f8dae0b32008c34f2bb2014c00847a58dbe17243d255e185ea09e22aac7a90aa952263b29488abbf5454013811706814fa61bc87a727d11f2626485370f9157761979204abb704ac2b38504abb30d3c0f4813aabaf16dc49655d58e861cf429755d382624762ae8c6dd1eb622bc4c4c8c7131125f637c897d2629573e63f839b18555736197835eab9718d434353bda77a1ba435b55c984b20d7aae3c4570b2557162b694e6ab870da480855c184a227caadfc38711554e0e3a383870b624e0aadec36923454106068847f20814c2e18c930aa58b1d1c2d8838b258956ee026902aa40b0dac902543b8b5a14cc461943b25b14e6629b93990ef141be0f7807701c641baadcc1ef03291f9602887e4ab6f40cc13b4fed9fda1e3c3d384c2ab6b19e48ce55b3805a03b40d080c703164efc02e55b1a6ba1054a3e802506ae09daad7c1eb0a1a54f2ad6c07905e202eaad5c42722d156a607681db031508f614f823d0d6d569e2f881e126ed569607e93748fdf00b43f755a38c5e1ae2999c5b5266556861308666ab3f032402f559d8fa201724b0c6c512c1566e07584d50a21566622586b6a6d716a49b554078b7a0494a0355978ace4762acac0c7040a423402e559387ce4922453c5a70a82229a913d2270ee9564636b87af06321c7a9ccc8d910f24b6247ec6250d8623ec47e88ff115e22ec3e39398ab1f0c0c3639428ab1b0f9c4d1558b8d06542290cc7ab2431288e3ab8a22a5ff00cc97f430f85ba0c3a2aac7650aa955863679560a90f16f4a43525b8862496a8e5c0c1239547862d491e0aa6b16cca9a54d18b6e5342125c6d904953e2e3b38f8aa5c7015497147c380a61f0aac4c7b113d1460e15e91828f7701bc3dd558783ba54f2ac2c41b00620172ac1c8270fa2016c0028266ab0301bc6be557f807e40829fbc74927ed55f63a488aa862f0c5c18880baaaf7168c3e045558aaa1e1aa23c5ad288d55e602583f0aaef053c1998340aaeb038c84a55738482191aab8c56326914e36042938caa3b543ca8e53e182964f843a1923eaa8b1cec39e8106aa03034c04654db8c620f9432a47df81861f7a704c5b71c1153160e7901302f150ce3a0873906c14efe40187cc9c1353542cc91c529b5334624484bc8e2f3344a19411da98a04741288e090e2d47a61f695009c1316f436a811d04a24efca6282d32a8a1c24704424b8c66092c32b47178daa47a436a82d30e2e1e82ab7c62f0cb5517e3b6945eaadb171c7eb550584aa5412ab5c32f227955a637595530e4552eea5d85370a86324aa9ac5d308e54f2e77d8e19054e3c82776c1251255047677686d5279604c48d895352aca53140eb83ed2a020934a8281750239559e26e8fa2aacb0f94ab1c4db0a0d558637386b8a7271da49c95559865e537aaa2d5590c62195a78bcb8107222e4a775c5ad0b5234024b3cf1712ce3baa776c6d50c5e3bb434486e72a8d) (q (ReplayFast.packedGroup 6 0x36cc1a68dc503b202dc05a87fd1fd24124b63827f050236c46db8db921a61c647de82bd1b5e36d4063807104561c94371865f1f6a371ab63c2791b660d346e281d9016a4b9c99d9043019236c46da8db7057a434a829d05300c15ae613c8db300aa0764828806f1b5a07d441455b18c6a1acc34353ab812e028c13c8db303b2121c6e181f910513de604b80a304f236cc0ec84831b7a20a40fa8dad0d6636d41158f78a2ef033406490559b5e5b346b94c73819257fa154c1f103de5b446d5427984f25b54ad8427998e65b746d5827903b202d46b982a9018e45dc82a813f1fd21f4402d802f250737148758db098e75b1c63942a99b5e07cc6e182a92e361e8c6e342a99b5e07bc6d68279016e02d40578d4b045a08d46d88db506fe084410a820f15fa28cc57985ab071606f440a88130f3221641548acf27560b2a8bbcd7304f2031c9418dc72e3608b411a8db11b6a00bc02d87d30f8a4d348bb52839ae65c54941802f2e2236c2941c2792dba031c0ec96b900b6002494156b980a209e40ec80c705d2414282acd7304f202d46e0850d1b8607dc0f98dad1b5e371406390eb2dba41540178db098e756c4b66817d06a20d5c8d696b884f331cc05a8273004a09e4b5cd6f91b8931ce1b58db884f3076405a8d731b8a5c2c93a8275250a09e46d897191b6a0d2414196e71b8e01c41718db71b565c748708c731b7e36bcb5c80cb03de484c3e1571d9ae636e41418db7074a31cc6d7571b816a5606ac08274ae3336c414191779b8a45dc6db57178b72141ab8ac487090212146e18dbf1b7a10bcb1a5133888644cab6ec3492b6302d4b6e827298e7371405a8c73069219e413c4c739b8a35cc06380b7016a5c446d882831b6e36e48bb8dc705d219e413a92852b6236d428596a700e2370c2438c72a2ef02a43399191250a45dab89c06f0f855c4605a8a1911955c3eaf680711b695c3615e8322ac9f23e442e80052c9d5c2e33c8dc4ae13126420a50ff85b60ba46db8dc701ca123c87f5707ad66371ab82c39118ad5c0e0709124ae0310e46e256b78742082a450cdc70dee1204068865f05aa02e428584052d6e36ac02981e92dfe36cc1788db524ee228437256ff83d2014c1a6915f20f6422c412800d04d5457e004800b22bd5ade20496b6adfb371c05c80ab0902121c6df8dc30812101431a8e89244a174c26156fb9fca3712b5cc47d08fe36f46e196a72bd156063398dc4a51b14ac6e14fbb88fe3eea936d6eb1b7d209e28580df0866209c946865f1f5a5ae46e24827a4da209a946d28d223a36c2133c00d04cd4cf699e84451b894cf606f8fa900d149b67f4926c9f5300fc6d8827d1b6e5ac46d58db901ba05c46d781dd02ee37141138019264e371c17395811b7e469c7d4865f0a160d3499e826aab0336ac06796fb090236f47ea84911dfa142c3b495811b5a3e146ca852eadf73efc91556f9887219e4836840eadef037405d56f59b5e01941a4805100ae02f46e0818306aa0dbc6d982e503be21748d28071000236c46da90ed057a1bcc19056f3833e0652b78c1df05b62172b77c07105c241ea032c0652a3e5bbcb76c15b1b71547e0b18db880cb05840ac80652dda36fa032c15f029611f42408dbd1b8e01ec1e095e91faa1dac34180652a3d5bbe0a5847b03060d641a996ed1b7e37142408dc70ce251f2b76c14b2d62060c1ac8353235a458cb75c4311b895ba61e08fa8adcf09fcb72cdb906aa36cab71c3bd23d55b8605580ad0de1580e16a82d705b20b746da8db32c06371ab6fc4811b8d5b76116823706895b6e0568068adb30e946dc56d78196017ab6ac3551b714ade95b8068a23f447c03456d3919636c2b68d0671b595b3e216967ea5e301c4978484584d2211483280012c9d5b360b88db8ad9741cc6e256c99b825b1e0bb8db8ad8b077c6d748218002002c41056c38ce23712b60c50b027520a64148daaad7f07946d656bd850636c2b5dc1df02b636bab5cc0191f915ade20696b58a565ace3d18dc2ad63057c6dc46698cde19a2b57c42b264d591604281d69c83135cb224de99bd23902b56d6ad17e60e6c62356ad872a2fd61c88be097c72fd41ca8be2ad57148428c8744ad53557c5ae839b16dd5a9e292852920655a96a6f8cddad4a0e44b45839519b95a96a6e85412d472fc41cd8c44ad431894332569f818e0812b4ec52d0e8954ce2db95329cbf5a6c72f84611b7d5a6e233969988b636f2b4bc4992b161a0c0128414ad2b03ac3e15693890243b2b48c48710b95a3e02683f6a1db032c20f84ad21da0172308c38b0b5618429c0c38b2701572e37395caad1b3bec788827f1b4137ee10886189af738346fd8d7a8b0b07dc2c28198ad170e44b44c39517bd54ae1ca952aad0f1b3415c56858d9e554c375871ead070e2c1c18a6cad0306cc49a4af587222bd2877c3890716291a5f1c39117c5062607787db0fae1f748358801103a419c8778188acff0104034560593360fba2c1c5832c0926161c88984acfb16ec10c94aca46320f415b49f186d648c24f1c07b00f245aa4ecc9d90a6e15044f849d993b214ec4f1567b894a1802b3cc4c90a6e13c2725c7ad133937b66f68e4aa47316e42af9238a30b01d403c9184acef157c9a4512b80ea01e4895495986f25222488c91112b14ace2d987a0a45f1b4c4844e8380f6) (ReplayFast.packedGroup 6 0x1abcb4e56bb8a565c228cfc18d1e0a03f46d681e52d7236cc02a806f020203fcac08023014a5aec6e1919f08fa36f4295867b2bd1467e01180ff0202467c0c656bb88fe467e33d926d24b93c1600d81d9017a415405d848f1b7d063600d81d91b8e063405e9055017636fc24696b2831b371c0c684af828a5acc011919e831b371cb5c8db300aa03f4011801b03b25b1c39c8769031a11ec24384811b8636fc2f484af22c506366e38dad03ca01bcac08021014a201c40e87a31b8606342498f052d761afa0c6c1e501d2006c0ec80bb0bd617a42ba85ed043e06346d7839104155b1e08080ff0c6a1d12b5cd6d52d715b1633e86850e895aee369829ead7300841395581ab020ba46e35581a4320b540109580ad2f17bc23f88a30c2a15d4a0c85d0ad273bf46b985ef08fe41546e2842b1b765614a0c87cb11361744b00c5750c2950660f581e11b565bb46d7513580a211fc82a913485c7436cb538dc30472371c11a8db505c601c42409055004a506420795b5087236ec6b980512d36185426f90330a5a36ac0f59134a833124435f50db804a57a42088dbd21b637127ddc1e11f75436e215922a866b1b6c1128025002e197c31c960106920cd4a0c876b04de149c3438db3222e0b9c1358d7320ca1f2cb488dbf20aa561486d8dbb1b6219442159154ad2310c48b1560180420764afcd6b5029d43ce24084851b7e43cc6de559f83d2014c82a959f26361f2c3e787f5027e04e4285800927565a5c6e3531ba0aa56146dd83bd00ba105c20f8dc51b824c6c33c96ab0821567e0f4805320aa0004001802f027236c4835927f0d06371c9d5c48105d241ea9a9c0551b6a01c43e5885d267b36e499dc1e92d7636aa971c2812b3d484e6dd85f91b8a10e49098d731b8e00c437b9692a42717e40fd9055093210e4338919d1ae636ecac287d1103a5b14b5b4d7d8932076417796f70026445c6e247b78a1a015403981e108fe17e482a81d905b21edc3f58d7d20d2067c45196011b59441e28585750ba142561779094a20709f4b658db09ef3031c02e4e5f85c60a4a154c2a9003237147e4882787820ee472f8dba855353ec154860dae1636ca154c497081a14ac6d5850b29f6197c3068dbf055241546e286711ef2371a154c60d1b7e1204154460d892e103429582790553371c9938dc484f35b346d78dab03ba4cf441341d984f235cc0ec8417055236fc0548db902ee3704b3f84191b7509e60ec8417055236fc82a82791b6602dc20f841b1b8236ec6e2919d239e4db432f86710a16148c6e18dc71b5618347bcc2e72dfd07661548dbf20aa09e46d981d9090211fc23e8dc71b8636f40fc81f7078236ac6d6834d1ef235cc8338fe91b8a1f44b578fbdab0a36ea7bcc2a91b7e076423e8dbd08fe370c7bc8dc1086e58d27bcc2791b660aa46df81d908fe370c0fc8dab069a07cc6d781f7242611f46de83c10902371c82a85f9220e4d4c30a86e70bbe5c220ecc2a91b7e41547de91031ae64b8c7bc8daf04f236cc02a81d905ca029440e933b1b5607e46e185f31f761bcc1059353815202d41cf83a1064e36da99dc2791b6601541548dbf20aa4b8c0ec82e520f620941a6826b001a1f0a971c2a91b7e415413c8db3016e01cc037809b1b7a36b41e081f503ee36ac6e196ff0a16143420684371b81440e1548dbf20aa09e46d9910300de00040048dad03ea36ac9a991baa207371413c8db305ca02dc8818dc70ce246746dd82a91b7e415413c8db300aa076489ad07b0f9e5612881c2a91b7e41547de82791b6601540ec82e720f6440c3e7827f2b0a01746d88dbb00520ee421591349ef30aa46df905504f236cc0ec81f103de3de46d550558196033c82a4fbd8cbe3ef46b997012d9a36bc13c8db3016e104c77e850b1b7a01cc0a492e31b553ef67de827924330b946d94fbd8cbe02dc7de8dbb21a746746e24fbd855236fc13c8db300aa076401895852d721f2c13087f510ba01bc0048dad027207d46d54f799b5a484c172834d2e250aa66e282a91ae65b346d782791b663ef46db82d9019a3de27dec4450e3257e27bcc2a91ae6111413c8db32432370c3068f7900de00246d681f51b563ef41a690d2a43348640fc8daaa43307dc6d682791b660d3486090d3a0ae09e46d982a91ae641cc6d88227088a02d499d826b04fa197c6db871921c248643524f79855235cc13c8db300aa07640528fe92d6236ac7bc8dc303ee43046d64f79855235ccb668daf04f236cc7bc92e29f7b0aa46b981d902763de628696c8908705dc6e046e380624142306c4870906371c7bc8dbc8553371413c8db303b202dc05480b505ca0aa46d581f503f207c46d68dc31b5e01bc063860d1b6e1c643718fbd102e082c2f688429f7b09e46d9805503b249ac42e8dbd090e371c2188f7987824c9a371c39f21c118361548dab03e236bc06381f51b5a01bc0fc8dc31b8a09e46d981d9016e02a414083a10c1a082c2f686e3108717c426184431b811b8e13c8db305ca01540ec86f30e0e23ac6e39691108518361548dab03e236bc06381f51b5a01bc0fc8dc304f236cc172805503b2206440b908110ba4eac7bc8dc6855309e46d9834d05ca37140ec80b7015202d437190c1055204fc6d68daf03ee031c9778dc3234a36dc2868db121a61c646e082c7085e183426146e384f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc24b96b2809f04046d9865f1b8a09e46b9804f23220c8c6e380b905aa0bac8ce8dbb00621ff477e8dbd08b6209e92d8dbe8ffb371413c8d73082e10c46df905509024d4c7bc87fc809f04046d9865f1b8a09e46b9805103b20c444138dbf20aa210c2158dbb0062013c6da807105be08ac7d48dc3092e02ec03b801f00f636b420a8dbd0a5611f41db93171b553ea62158dbb04f235cca0c9134809f37142158279000a076415e9105009e0fec20090db1fbd210e188865f03b206343dbc7b70175209e32f8dc503b2122c88a84310f6f007c20741018cbe07641768dcb05da09e46b990c7020109e613c8dc485c74a346d542a980d241b4890427984f20aa46e38439104e4c9a154c2791b7e120436d82a91b6e580c82a96b11b5610e46dc82e31b661edc0398dbd1faa3bf4285865f2dfd1ede21c90e904f236fc82a84812d6236ac02982a91b6e580cb668daf03ba1fac45186db1b720b8c6d984390be61edc6de8fd5220e18523dbc2a91b6e09e46df96b11b565b346d787b710850b8e21c82791b7e19e4b7c906d26ba0b8c1e2841328be09da154cdb9237a36ec06e96cd1b5e09e46df843900d205dc00c8dc10bf2106415496f90c323ea2874c2a91b8509e62478dc72d62111406f80690032458cb7c82789f532c6c7d48db2a18f431c24c8dc5219b0b8c87450c7a08607646e5505783b2125c82b82ed2086372a82bc4971b6e431c20a850b0a565a9c6d590570f961fd413b834903d204fa863c3b90782422eb4c8dbaa0c75a7cb798daca0874d8c0728dbf06af36e41a4835506ae0d44acf8daa9e0b00bc05e8f7900be36bc14180e11b6d352e1409177219923ae1dc9177095a371437b96af1b8d20ce3ea828105b245dcaf4850b2d2e370c29588299b5607a441445f5883a36ec245919c84f309e46d9448f9b8a19c42fa8dc5091e1c1c89b45f59b8a36e438385f51b82110c3c286710d4917d66e28db9106636dc82190631ae63c146d791770e0e123c36d849d1a96422c03087d10fa620743e290f9087636ec01881df227223ac1d090c70d8e082c1c685f5254d43e68bb848f098617b484ac1df2d6d418e7e4844500324c9a821c48f03b2410c6d98281220635ca782c48f03b25b340718d731e0a0a046d9904385ea19cc6e54f05a1f237040719177091e418c84a8db50f9620c48218db305ea3c1287cc0e30e0e123c8995095ad9a35cc2478061211710746dd86712339410e832904302b60d346d5506383b255d2782c1d90ce656b493a8db5210e36c26bec3b92d5d20ce6e28707091e039484e47fdadb236ba334c6d305a518360f0926a895f039484a4141895e07640a082ef222512be002801d0026007c6e2867108624a1a0a0cdaf1ae636dc0a0847b03b24bbc6d984af09721a0c37844af9b5e35cc0a0847b03b217a434196a704e9050617a92ef1b6504f6249858f08b104062458dbe812f040c08296c4800b00140808dab02825c2c0118097081e04f49364141869a36ca09ec1011b5607a40118097082a04040a08d7320aa142c6d580e9027604f47f484810fa2371cac28dbb2d5e37120a0c023012e3c1209ec023012e103c20b84150a1604046d5958101d204ec8348fe90002567204bc1011b565604074847b092e12442458dc31b7a36fc0f5807320aa41a42458dbf20aa04046d5805308f6125c6e181eb2b0212446de807310ba1f2c011850b0a1a10446e08429086e36ecac28d72800b001424b8dc3020236ac23d81eb091636fc82a80e92b0212446de80730f85001600a8097000a36fc09e93b11ae504f60a08db722ee008c04b840f0cbe1034ac0813d1fd2584c3064141800a36fc0118097081e103400d81d90282039488a9095220a5bf2002c023012e103c32f840d2b0241543348dc30a3a37041548d73106604f420f8db70ffa3fa425790490fa236cc02e800504d520ce0118097081a19a46e1851d1b82560409e87fd1fd2412420f87d120ae20cc6d94669a0aa008c04b840f0cbe1034271850b020236acac080e903d611fc845806f22be36b46d981032d89025e3348fe90fa235f46b980971b6612bc6db96eb1b7e415e8bb95851b763ef6ada8dc4895f00840ec814105da12ba04bcd7d1ae619a47f487d10ffa412420b958110663ef46db8097028135f6b668433085a10dc6d78dbf1b82484c6db81411afa5b7a7decdc5086210ac7de8dbe90670a04971800504c904f60808dab01d2142c09e4669820236ac07481e9027105060808dab00a6560407480230cd20bb41758db31b6a07a4038814120f641546df96eb081a103c285865f027a415c3924669820236acac080e90046006c0ec80bb2dee02f40708d731b5e077409c87c31fd201bc00087d11b5a01740818105082e5bea257d0f31b8e1a0c13a418d892e1264b834141a0d620940a091470e490406ac080e9004603f407f81011b5a01bc0c68833095e371c17782f305ea36dc6da8db322ee0dfc02a86692d76370cb4e8dbd21f2120c8314669895e371c08080ff0cd112be08080ff095e3f8c6e24f05ae02103a419c0fd2d7d06360c6810101fe20cc334c6691b8920ce011818d2d76063478280fd1b5a5ae46d9802301fe0404b63919f100e03a46e188331b7a43e41bf8db50d621d142969708906736b402a86b3106636d2b63d6bb1b86120c6de969dae12) (ReplayFast.packedGroup 6 0x1c40048db502724cdc7f48dbb0fa25612032c06502960634032804f04f235cc0b18db320861da41324163809e06340708daf00ca14ac6e181e101ca36fc23f85231b8217e413c8d73083e4d1c0b180bd00a2098c1738405163630044ea825c85cf2d2461683f904bb097442e4263809e06340708daf01ca36fc03285231b8217e429593471b86058c28580bd04f235cc028865f2d2636f4306825f04c62baa132c04f00ca02ac293880882c7013c0c6806504f235cc0b18db320861da41328dc10a3640cc85681632dc90996032804f04f235cc0c681631b66410c3b487cb01ca36fc05e80a7000a107c78295851b6236ec851822d06b65b8a0b1c8890f96013c0c680e11b5e03946df80650a1602f413c8d7304ca09fc6e28db11b72058c6e0841f0bf23de4ac28547005236ec27582e38ca243c2132c04f031a03946df8065017a09e46b991530a4637020c6c0650a4637046db818d1b660b6413c8d730502013c05e82e3083e36fc6e282650bea207432f958285c701942958dc30a46370413c8d731b6e06346d98281009e02f46a5881b10e609946df847f0bde12b4475922b0dee36ec6e28dbd1b8e123c338883284cb01942958dc30a4637046db804f017a038c6d781e10be25ada0c6c065009e02ac0a585270a5a2022032d51f000a07640a780650692013c05e80ad04f235cc0c68dbf217a03946d781831b6e0d541ac83531b6651f414082d903be197c422418d800a07640a7804f015a09e41328dc7031a36dc070818306b20d4cb61947c84d314ec2a08c9e84cb09940c68db684cb09e46b98dc1083e00140ec814f009e02f405680a701c236bc0c185f906b20d4cb7a947d235a1f2c19a8027005201720c6c279093a013c17c96ed01cd013e0c6804f092e24ba027c18d0cd6099417b8dbf009e0b9c6d982d904f235cc140800503b2053c1a482e30f964194134865f2bd2452484542e384ca0bdc6df82791ae6013c1738db3050245dc24780611b76105c14bc3b9081909960c681e903da0b8a0c6c2f71b7e0bc402782e71b660b6413c8d73050245dc0ec82971b6a01e40c68dbb0062106c24787e50f961f4c039800b20ca1f146de8265092202ec1798dc7072a0c3a0c6c2971b6a01e417b8dbf05e2013c1738db305b209e46b9828122ee01440ec83b9031a41ec0398dbd092202ec17986e30cbe228441086e5882e3f52371c0731b7a1244869418d852e36d403c82f71b7e013c0ec86e3031a103c05d840d05e6228214bc2f71b7e0bc402782e71b660b6413c8d73050245dc028807104564bc493b907b0cbe20dc3e7848f1b760ee4371925d1b8e40fc1c882968dc709e46b9804f05ce36cc20b8d4a891f00c420d96d685ef123c37282f71b7a01cc3db804f05ce36cc16c917705ee36f403982791ae6014417882810cbe3ec43718dba8f6f0bc402782e71b660b6413c8d73050245dc028964e8dcb122c0ec81e903da077c6d58dc31b5e14ac30585e885ef1b9417381d920e2013c17c82f71b660b6413c8d73050245dc002865f0f6e10142188829029e1dacad847b79b8e3f54178804f22ee0b9c6d982d90a165bfcb5a8daa8dcb5bac77e42f1809e0b9c6d982d922ee09e46b98281105200140ec8065029e14ac6e1847f090e36fc2478dc685cf0bc43728dbf05ce02e46e295b50cf236ec77e969a85e30b9c16a82f11b6a1b946df80711b8a09e46b986791f52415c6e146e5add6371417382f105ea19e48d38efd078a1afa335c1e91b550b9e1738dbf03b2122c05d801f1b8a19e421891a685cf371433c90cd0cf2076424c8dca809f09e46b98db71b8a209c6df804f1b660bb433c90c6809f209c6df8db703b219ac027848108fa371c6de82ef00f602ea027cdb91b6e37140278dc706ea1eda027cdb7009e0b9c6da82df104e36fc82a82791ae6014499e807120f620943928349000a07641a695f91b5519ae1738db504560b7c13c8d73104e36fc82a8db7009e014405c847b092e12646e18dc703da01c43f587e910a220dc3728e5f0de60a8419142e784f235cc3358db904fe36c44138dbf20aa36dc6e2805103b244143fe8315266e125c24884990de60e946dd8dc31b7a371c6d7841b00e60b9c7dd466b904e36fc82a8db7009e07643359105108611ec24b8491093236c46e18dbd1b8e089c03982e703da23e2335cdb9104e36fc82a8db7009e371413c8d7300a207646da807105be41e4412904920da19ac05d847b092e1fa4497c1ed1b8519ae03d866b125d41b66da807120aa09e46b9805105de371c99d93aa8cd719ac33886be9087209c6df8db71b8a076488293370922422a413cdb724b637123fec2eb2e190c5617592d2820357b485182d0809f37144138dc5009e1edc6e381011b66197c18a8efd1b7a121403982e704f235cc02881d920aa1ff41759105063e0c9c24b82bd0de6370c6d8827f005e210c6e0905103c207ac6d7815d1b55210e20f85ef23325b5a3fecdc5009e1edc32f83151dfa5a6c6dd919d01724c8c35d4315882e04046d98dc5009e1edc6e382e7086210ac6df8dbb10860c523dbc70929910c560ec910504f235cc0188dbf20aa04046d9848126a60172027c1011b66197c6e282791ae6076402787090e320c546e38dbf05ce1edc2158dbb0062210c88287fc9087125c2488dc31b7a01cc7d447b783b2)) (q (ReplayFast.packedGroup 6 0x43ae29982f0a1d344fc8b550db865e1d12869c5a923cd433e3d791eea19b077410347038e1a1c0c3d050c78b3e14e42e18fd6a17b19ccaf050b7a16e29141c18a42a16f0e241c28a6aa1170e341c58b8aa0f30e341c38b80a0db06540cd81f70b25419603e82a512cd415e8d6840c963b49ec82b83d51639418e0259170a0af0f7493d505581aa023a824c69726a9410e34b8656a07f13b408a50358862456a7dec41d2b4e42347bc47f981da1fba0eac049008a0752148c22b0ff20a422ecc5d9091618627d4c7ad06ea088496e49d78da6275a7cdc32f1e7b55aca4f4f1b8f4e40d2782c6d71aed3bde8fa82510be93bbe07b81969c1b03dc0f781969c0b46b42084df584a21ede3cf87b724aa0d126e5c4e709ca3e8a6e3c7ad23dd371686f8bec9b871b343648bba9b8312548cb446f8b52128423795028baf175ca994dbf9f36191a4f5c6d713d536f6010801504ad36ee36386dd26824d926dcd4830c8536de1c3928e9b6b129437c4db38d9e1854b0e4db18eea0c1c85c4daf8ae21d9c3c64dad8eea42dc1434dab8dd645e26b9d5150689352e1ee93149a5318b4346944a9a235794ade4343865e0dac0938342982f093c096834497e30dac8d14a93809200fc0bf49d58b621b143e04367865e0d9a4becf2106fe3aba4bcc32f0c5a51b4a1f492f865e56f41b483ad075e4a041af48f987160e0c53948eb8b5e2a4a466c07b0926498a0b1c1631c1a37d41518e0491433db437b8f3c90a334442e38d28908b1dac1b0484383ee40da419c73b0e860d82414d5090d71209e18c83ac90431b5c25f47fd8d8618944be47e58aa248d23dbc3e507da13fca7e470f8666046c90346e3871a1b349e64677871a1b3404085b1279d19ae1f385050e7e49222fac6d90cb5146e36d95a2851f1b4c35b426784ce0e541cd828e891f0e6c5bc441581de433a1adc6912b210d4e1cd8c62851f1cf4a318c4484cf1da43b58c17214223644578879051e30ac1338b670d960d4c39e873b0262587c1abc34506ab0f2cab942678ed60a3c61590a111b221e43b48c1704ce0d4e60583358a6e0bc2187c6d32c820b3436d897884cf1dac36991af04ce1ebcb458bf084cf1b4c8d7876304cd0a3e3b1828f023a0c3c36c8335235e099e13387b2866b0a3c3b58c010ed2428446c8879182e511c605430f8ed60a3c08e90a111be1f1c5b38c2f0d8e300425186ff06062baa147d0a111b221e43b58769182e1ce439d868d051e302c1f38d7e851f132429b87470b5a13bc1e583dd1856195436086d9051e2d9c1c28bde85ef535c1d942f189920f74173c5ad09dd09e61c493f684cf1cf4a314263802a046c86c425d849e04cc1a241d98e821ce41af418d88fe07b442e416382c63c6c1538ef682c70ab41528eee82831e740eb40a385de1c3c1924065819e466a027c2ed2146570c18f402f8de2125435e4005800a486400280a3009e029c13c8d7303b20b6c87f8db71b7e0d5c017400580ca013c05e82791ae600140b18141217a06344148db282c70b9c6db82791ae60a040b18db28283001413c82e7009e039c0a08dbd1b5e01946d58d7304c636cc12e87cb0fea4194b758fd51dfa142c32f826711a905060328dab04f21214241814084bb36bc1318db300ca36ac13c8d7305ce013c0738db7017a016c12e96eb000636ec7d8932b0cbe142cb098fe911a9098e131804f01565b4c13c8d7305ce36dc02780bd2bfe1f4c3e282f1269a36d2178c2632e163dfa0b1c2e71b6e09e46b981632d790b9e002804f015a02ac0ec90f31b8e371433887091f69098e00280a100ca36ac02780bd015a09e46b9834904c636cc173848108fa371c6de83c11b8a19c4b5784151b76142c957958485cf01946d5804f04f235cc6df90bd01ca36bc4668db684c70d2405080651b56013c05e82791ae6058c6d8818d1b7e03946db95ff0f961fd409f850b221637120c6c2791ae611fc2408dc31b8e1a0c82b41419b8e05046e14163809e02ac8758dc4800b01946d5804f017a02b413c8d7300a207a40c68db701ca36fc0028db3069a46946e281631b6100160c68db7000a00be13c8d73214636c4017804f208601946d580e51b7e07a405e8051215a57b46e282371b6a19dcb7787cf2635063600282791ae60634141828104c636c41168db2831b013c05e82791ae601946d581e9031a4b9c6d9418d800a09e46b9818d005e36c4116804f04cb02ac139418d80ca36ac0f482791ae6014402780bd031a414212ec2791ae600c412e418d800a01946d5804f015601c4000800b1b6a06346d8822f04c609743e5906525e6232c6d94263809e02ac13c8d73050209cc6d9425d809e02f413c805b1ae5063600280651b5609e46b98283031a36cc1a6891c831b5c3c002c18d1b6600140378dad00e636f40388db5009e02b46e292851b7219b43b583510e8a1644a9b4005869201946d581e9009e02f405582791ae6014442e907b0f96205c835800504ba098c6db8dbb091e0a0c941400580ca36ac0f4804f04f235cc00281d91b7e42f40728daf1b6e419c1d0906284c7013c0568fbc84bb09e41ab8d72831b0d240328dab03d2013c05e80ad04f235cc02892e7234a0a046d88dc51b6e03946df816382c6217483d87c30f962094006958504d636ec32f919c82c7013c0728dbf00ca36ac05e82791ae6) (q (ReplayFast.packedGroup 6 0x53c0ae94c50152439aa4fc231009a095c3288f4e822b107408a804d1e814a7694e819ca63b03ac0618033021e1fb43f887f50fb6020c1528f1d1f3e46ec785411386820d1c127901102aa0ccc124811329c60f547a04115883a538c7a041139cae0a8420b94ab1b3a00b498e81150226067c07580ed1cea470c754531d8542105ca558d9d005a1fc43f987db0fa25324766931d1c2602fc041819f034e56e4754531d8542105ca558d9d058a3caca4f931ca9931fcc3e887f10fb60a8420b94ab1b3a00b406391cb00b6384c162949f1e5552ae847941d1c263b348e581ad0066581c3ed549f85023d3c785867904ed522e03882d720f5520e07284c2a8eb1e7c3cd94aa84a71b6434b82530496257a6dcc3890d960c041218db8a8db1cf43a08686979f1b243668bcea8a31c24ad148d193f61894468544d8d8a23a24fdc62513f5512e14d823ea02b171480a54478e921b0cadf539ba7362362280c4d70fca154409483b90a0150e62a092aaa83b036c88e54198d1a366aa05c4ab27014fce24a845884a7094c32a53e7829a041a9e7c6ef2391094e8fa82530cb94f3622586230db61ada171c04d05c5444688893bd87220e6c52c5165817e459248bc4d7122d4e6e43c92aaa6c7150461f535d8b5216c455f53538dba36d247ac4df11ea164a170c2e505c23bfa47ac4df08e6470c47a5331a66256e430c506da0da16629a6c10303354cf62a885671faa103405c94230e821cf43a1933ca6830e44628450f8ea613442e1850ea67b1adc36992790d7d04a608c8129004d3ba60a18ee8a503076c940533b8d8e51328cfc6c9233d4cde0ed95b29f7b00c47de532f83ba04fa884c48922114cae3ac93e6a64701c4b11531b8d9e4ef23efc1e50fbd337e2178cde8ac316e42b052298ace48a2801c7ab20053c163d78f049b5f0dcc6d750438daa410a80dc2c12035447e06e911e8147039405153178c72582a97cc0bf2bf50d3e18c834ea5eb0684ad452f38dae54ea880c5b5220138360df8e0ca32b1b448ca52f18d9e5872977c06d2be906760fa819ca5cf03648e652e38ea2533296ec17529fd0cde19b9520a5b71b3ca8d52d98d9e534a092c12525f140562d39014a5a71b3cab451fb8b5247ea957c3b92ac5337e245900499b333642e38cde8fff1ffca9e511787721e7c0bf8041085a036c1f98feb016e088c844911728e94a3606a91cca507109c8ad502180924082940c0c12ce549ee0f1960ea4ef0a94b0847e980a607a43f44e058e721d047024b638f562d8a3fdc3b90ff542be8578646a4a716a41ee854124a549b609587e4a4d716a4931c6c91155424684883808c23080c3084a278b5259ea2a7c54f144d49563b2854f0f0d46be36b91aea4571d8431282610cc9450634a92da896f1ebc18e86d50d2e12da262c4c525e917ee26487530a82169c3b988a711b2235c4708879110222a4b3c92d90a22566c2fd803903ba043c06787f1228145268a4844885571a4c155522982520fa428252198f4e44ea42ad36510aa42d2909c11d0d4536d63628db4a4171d84ad048fd8eae1b7447e939aa3cf1d2c90545618ac2140a8dec3e10a0115ee2d281870af546969148774a33f16b49f9519b8d8e4dfa8ccc5432871400e3b19002a2f31b748bbc6250cc545c61c686c70f8145ae1c587c0973b2e7448b515f8a864cba8a9c6932839451e26c93ff22a1209e3d7882685671b1c159424784fa089c1568035048d44e61b595df024e4042704ce0908aa02ec89bc5df2a653e5e1c680810b623e5c15d4dbb860636ea89ac7490e96334a899c7651b2a1d12890c6cd2cc5445635e86b722270bcc37851038dba1ff2848c071212140163098f8699cf012cb374b9d8c2e339c30d4b978c5a502a5cac36d23452d8e1bb8b61867e1cf43c54ad38c4a352a513c4d7246a140402583b907e52326197946c8ccf2e743338ad316c214cc4648a27172e1a645d84a279192401c51395dd172a1a641ca8b6891930de4464853125161eac5b18a26972b0e545af4b63abba557a464c6c30a662e5c56b83790d262ecc31286dd0df6231c46488af1176492c331824123462d8a513cb830d26289c5c74b6195a6199c5ce8b950d321a4c5d28ba70c4a1b0c36e86fb119222ec97b4ad395a615048028b6107362dca802cad32bba526a5dbc12303052e7e368956e95a72eac2998bb72bba2e7c5b64667973a199c2a0853315a62edc80295dd16d940163338b9d15a615045cfc39b17012b4e2988b9f0ec61a4c8028b83060e2b4a5cfc5330a622e7c5cb8bb30d322ec456b8307170e408c8028b630e7a09845118241213d2e7e8038b9f28a22e3a5cfca27060e2b4c34c8add06f21b0c36e8395159a2e7c46388fb0df217bc9cd4b9f915e492c12091a2944f401c2988b830d322e3456886c30c4a0de43ab86dd11fa4e6c2e085ef27c21be45ae875f919222ec3314667973a14c43798b9515aa58945c286670d321a4c5d28ba720462d843af9007173e515c36e88fc8ccf440c5d58ba70ea21dd446f88bd29362b54aee8b6104c2289c36d8666944f2e9c56a834904c2289c9ac82770662427a513c375144d440e5ce8b9517561014a4d4b9d8a7e17b42a28417173a14e45cf900722062e12885d011220f522c8d1510387222dca87fc37321f3157494550f383b21a1a878c1f90bd1) (ReplayFast.packedGroup 6 0x90412c80570d0a19f404b8f27009e17ac727850d1ed93956a2f951c9c9f39a43fb904b1c9e03ac9af8f3320a63b4a727ce5520a6393a734d64d24f63912340c22d007e0d04197827301621a720afc22d007e1a040a9815f23420d0407f832f04e60554aef80b50812053a340c2a9045a4c14340931926b24a1413a9509016a39fc0b2816b26e211c473c83ab1ce239a4735837f18921b746254e7f8d0239ce50c93589cd739ac1d08e728d0308b401f931d04e602c4340817102ca0d0434ec3ff2a291a06116842d263a428c732803f04e602c42028f35017202d4340843708661a1433e83ff2a2a3c9c34e85eb02fa187c1bc96a51cfd1a0617a8681209e232a982c43326094d8e2cd85bea63b1dac8275217a6724b8490b9122a60b0aa4116958b0e4249fc8518685209d3a0609485049cff3a043d18e7ea3434d648c3c1531431430603d8e612271413e1b590c09e6b3e0caed4f278e8a139e27384e5004d3b562a08b2c9cc30f1cab5409787fe025c013404f9daa013c7304e7b8a6e15045994e6586ea0eaa713c61f2cea17aa46ed50b15cd06267e68daf26b1013e0fd8e651cf63adc07581a1009e389c8d08f3507420334102881b103241ac40188dd230e0d24af68f26809f06840608033209e062404183a10542013c79a51bb96b22b8c1828b16a3430b14027504f834203b40608033209d439e7988f591eaa1bdc67650d789021bdc25650c580ea3d9e717845f1ecd43061978360a0a70e845858cb7285e36b2422d27f02a62112822d3970172520a80fc62f279e44527dcc5a92805039e10f80e699db33b469f8d250a66343216fcd3b0b8e347a115c22b05be0a4a1e6d2f5277e0f327a8c6d30c7a0a6c35c4f1da0a604ea732c1e903ca077c7324ecd8d325222154c4392df219e401282a9015609d273acfd32971395e03c936e91cf01bc86247f38a1a49ea3efcf4b1c3211847a247dba9f63f4a3dec1e103d639aa132c26500d11a7601e9632876b16c42d68a90858f137c29741158d3a3d52089c5ad2789043e01f91b4818711540614101871a2dca061c5b30baa165a01cce57022a04048e18ea901da01bc808834706820554118833301863cac842924f2146384c78e8f0b0066069c11580550226043c01c8d9d058e0ed4013804d1e82111c0a785230fde3d32223c0b5015207c48d087be858f03b403790d68073395c080811523863aa403780ed20220d1c1a0815501863cac8428e13034e428c785924f1e3a08ac02a8113066608c439e8743007e3f04abf8161236a0ed47a6895f00723d02087c0c1021d044e01982a1049e54541da87bd0fb6020c8e5810f817e36740ac8ecc81870d1c72b81150202470c75480ed05b6079408987f31c2600cc0d380c30fbe3c747cf924d1e160bcc02a8f51021e1fb440091d3031658047a34113868e04540808e570226470c75481e505f203b41638d9d02b23b341d581a1019a0e84535904f06fe00cc78e82c11c250b1e076802d0192239c02e8ecd0f9a412c08781a71c260a4606a93c682030454223810101aa4f1c1a34101868e395c7098033088e39d407581151f720a841a083332b723aa40d381011e56030c8224101888e04547dc8341066656e47549011054239d416382bd02023c741488f0a9f73395c7098033088e39d407581151f723cac070804f1e1646ec3fb904b203e043a7dcce571c2600cc73a8fb91f3e493478580b5069a430475481a701d6453c83350c1822a46fc1a04fb99c26395c22381151e3a3ee480fc1a71d5256e408183409f730a940618e57006639d407590448fe7045402290c10111111e72b8e751d9a045480883470fe6384c7dc8f4d088e05e23f9c033035a1fca08ace57033e404408a83471d9a439c73a901f1c2600cc3f9c0c10fe5407e873901f068e0454223817ca1cf0454873929da53a073a873c1151d9a0d041998347203e1d0c39e901102aa55fc8478161280e3d348738ea903a21e742dd83af0f16540416082c51e3a3cac1bf83a1189a4d8c62250e787fa404a80fc347022a3b34808819f1cae367401680c70fe639d4873901f03051fce0ef80eb021e413c3f683a10fea3cac8dd90a31e1504563f98114a183395c05580d701aa034c7958ecd1b3a00b4860819f20220d043a1873d1012525478550c181aa3b3472b80d31b3a00b406b8f2b017a4c1473a91c31d5203b40d081db21814c1606a8ecd1cae034c6ce802d01ae3cac05e80a903ba395c0758341237e3aa40d090c18742413a223c0d3088e3d3a81fc19f26713ee699c8531026a4c123f9c0db068e3ee47a7403980de00e49af87ed10021ed43f9822b1e150f3601680c700b504566ce83cd1cae00b41a083472022067c0aa90e7038205747098f4d022a4be43e6904b207e3d044aec04d29c50f3672b8d9d005a40440cf8e7501d60f340878ea90fda1fd440087f321823c2a3f9d5ed230e3c721e6ce57005a067c075810f0fe61f443f887db0fda01441a0834720220704709806d017e4be404182a1263a527c7958f41249e428c1e68f1d12ba3c2a873d01102aa395c75480ed00de00b4028834106660d1c118819f021e1fb487380bd017e03247098f2b008a0b14027924f004e3c2c78e83b512b9439e72b802d033e3aa4076810f0fe61f44808815500ae0d04199834700ba044c08a8f4d0a46)))) (q (q (ReplayFast.packedGroup 6 0x1e1a46ec3d71b7d2116628962118a506961ba900b0e8604ac0d5961f0666141c2da819b0b3a14142a885312bb61cec39e8991248e0904808884511ba2f5c62b8a6d18a2314c3aa86c90b86477494781a50989237609584a1007121166458c5d14fa12841eb899f1d66069c72e47e5897600e425084a518b506ae1ba812b248e404480581ab12b91f7e5ad838d14ad1cee340873b079604ac923824106ea402c19990110356013401383e518fe1b2439e8991190a1eee32388b311be428239dc37520161d0c09590110356491c5ef873d132232143428c550eaa090428285310e764aec63f878787ae1b246df473b86ea04ac923900b0e8640445ef873d132232140d5868518aa1cec6d685052c3e29d4298859d0eaa2de4366838d251d1cee12a824f009a011463f8b792c3e0f5c53a80811c1d1a1691495df07c23cd2340c331201519f634c83e70aca1e1c3cd879d1f1914262de85088cd71ce439d85651fe5176636289388b1b159c335448f87362d9a154c633045a195a0bbd49b175e14dc5d1416382ee058c15480df091e138e01e8068891f05dc027834687e7155c6fd42a985521a0c390911f009e468a132c2651c750d4603b938684cb37940d681a11ba5058e0b1804f04ca103405682a3868601a213dc57304e733347aa4265abba058a11cce19035a3b420b1d08f02ee1a0c02782390552447caf682cb02c6099413983ab2112059411085091f4e0a8a139c1730755099688f8273211e0aa402795ed047205dc2068163059609ec1328029007a3cc470c8e5b06a205840b9851d1cee3b447ab81eb074245ca1a8ce5b1e8a48f47aa84ed2c4a2e12151cf451e9e3d647988e5b24063d5213dc2a9047205dc139840d211e1a1481984df0c2a1f7a139c0b9015a4ada0bbc04f02d605dc3a18344846b12446ca8fd482ef05dcaf683512d8905de0b5823902ee141411a8017211e05c433e86850d06013c154827b0f361e7cb6281d706a2447c13983b1016a02e420691bf054654d491242a385961e6c3c382370d9e37cc6f68a530d02291213dc67d0d061ae211bc717072a325a11ac069014e02b420682350042138c132950f2d8908d603480ad014e009c11b96c5046a103433e868309be489211cc2a9009e010421683b9047201a4056816b02ee103c1f9840c84730ee42168041047209ec151826f00d2029c0a18026854710b41dc823904f60a8c20680b7029e03fcafb96c4854710b411c827b00820aa4027840b0f7509ee21683b92962103c29685270172052c819827a847310b41dc82a9009e163488f88451efe52c4a7d840f1f5a02e413d8239286e135c2a8900f0a5e1f940b285d922aa4ce412582a32796123c5b342a387563b1cb54906512ce0a8c6f847e5a01e15443f292b5222e05f2422c42d00820aa402796db0f770ee41f886850d06103426b855107e604648198e83004d0fce1f892350f3e366c1f9458d808210b403483b9085a4d1402080a72a1e0d82027c22d007e013c1328069015649d42c6931c8d0339ac79d458d807e013c116918704c9013e154804e89d301b40398dda84eb01bc83b41898b16124ca9b415f80ee3e547938eee809f057c027816509d205ac0c4858d045a4c64a84827526b204d409581230676481408b80b5032a1a0421995e9106602e471390e71e9d1a06027822d085a16349ac816b02be04d4a198123250a4c6401f92168b1b00fc027822d022e16341ff80268b1b013c01f8681224605ac2c6833b0162392442288ca8b1b057c09a931d009e05ac274816500ae10140c490a307561632340c04f085a05ac274816500ae268ca0682510f36297c1d98e4f080a50340c4858d8482096457244e982da013e739868106ea1a040278e4f06f2537a082c301060e2f4a04bc7490e96341a027c68102ee13a401f8105224623740af822d0b1a025c02780eb01de391a027c2a9009e00fc116868102e20ce4b628cdd0c2a025c202815f1ce2067c0e782c505820dac2f082731e720b5423f8e8d0f7603440678ec88f77014c3dd90611d8939c699c8f6699bb139c03d90c489d31a040b8803f045a14c404b858d19ba07442de84e8812f01dc04b4cdd8d0208b421682a90672013c24e8531007e5b14ac5810522464ce466e85091f061e7c3ce807901624fec9a182ce99bb14c42c6868109d30dac66e41058ee21a04216833902e2268c12886c10f3e54040eb8e710a12163420283ff2d8a13a4082836b2d4913a694b8dca820b4f2427481051bda42dca894e7182ee1a02735c307060a28ba2c6c04f093a1a04116842d05520ce40b8803f0c32562c342867d07fe100cb62858d1ce21e7c3ce85bb13461c7499c91232bd639aa738c42d009e127420183ff0cfa1a14116958b0d020ce40b8803f246e18840e895eb0f36268c89193391cd70b3c03c8f2708b24722734c55f0b721422727c15f026a4c7246ec15f026a4c7446e4dad9f06141a46ec24104b2015c202942f11b9013e340822d085a0aa401f817706d60dd41bc827320ea02c405c82f5080a3cd40278dad096617a46d8d6a51ee536b6340836b080a0de41ba824104b2015c572c75b1c9e537c57288dd9b5a2372572c391072a36c45724e4fa2360e441ca8be4809f00fc116842d05521a041b582730162057c09a8405017241d4851837906ea05dc033833902e2) (q (ReplayFast.packedGroup 6 0x300e2e385fa980316f43a1950f07d247da5ffc6cd1f2d2f5e0848a18973b1dac17790f296bf139c7cd4a6d865e28641b588f1067d296e1c58e50922f13849964787980e043e5f481a5021d06a626b85b90351152e2a5891683534ad42a58b9c821f296c0d48be9021e2f5c3c3839b14d92a5e2d991d694db315c6278f670b5e1b249bf838d1f522dc23c3ca91152e29b45af85ad0d924dfc7d4878697af296c1cd81a9021e2fa452d8bd70ef2236462b8c4f0b5e2ffc5b88fa91d912ffe1c693f697af1d546674a5b97d2043c60181a514b62fec2d78c0512452d7e9f18a9092471b249bf410f97d206940d48be9124614c410b812306ea491c9b9810f0305248e5af839b1246315c6278f7318a92d7e4918be90352300c5eb8bfb2a5a30043bc85a711b22ff45af821726152ff61c293f692472fa42dd90cf035123ae22b86b68e2f33642e285cd19b50ed6af69556835306a40d28be885ef1ec495841a9980e0bdc7c681a9076a2ffc47581a905ee3e341da8bff0a6e0e6c298871717fa16cc4914bff8a62313ca9285370b663144491c5d323720f0447a43b5a26a2ffc3bc88d912462a6466a8a910d860ed4adf492399a62a5c4918e5097ff315c6278c5b14da1b0c2d7951285ef06a42db82f70a622fa410b812306ea075c847818285ef0bdc86388eb15331d3c7b642f785ee06a254ac375240123ae1cd8bfa85ef315c62782f70a6214dca928c510432048c2e991b9238e595430c42f797ae1d547b641a9980e06a417b88eb15320e6c5f482f7035243bc54a4a9998ae316c361937e952b23ac5ff87550736315cb2e8c5a83530bdc5f481a9222e0e1c5488a99255a2a520d4c2f7180a1d540d48387199f2a447b68a9683530bdc60287550ee6236443c8be9189e29b462992ab021206a41ba8341269a1a9c7574c0597ae0e1c52d42f7980e3e345f48c0506ea0bda602cbff0eaa333c3b94bffa26a30146018bff275d0bde2988217024653ac0c1817d1f82067417b4f8d9f1a301e603839b18b9447e12090e78212491a7c6cbe9214223648738f8d21de0e6c88bd2ad2a4943be95687169f1b3e341cd919f189d439e62b90c78736300a475c8eb218e2a425ffcbfb0b422ffa667c8db11b244d449188ab0b5a55ec6674f8d97f63e3460250c78b5e169466746ef8dda1bbc05d4be9aa562fa4a95839b187943167ea91c8923f1d2448f5089a35a3f9283bc24327c941d62d590aaa0cb01347c1506186d63e527e1c12b24793ede09589f09f2b04ac80845078a0e354c26e84db049e3eda7a3d6831f2a30f279fc0ab1f85384e7098e0f9e7e117c22d8e0e9e7f3cfc2338e109c27384c7a384611e81414e00b829ea08309247c1500d8b7a04c450ece270a124d240268a1ca017167cb104ff38cf649727e8c3211e613eb606b808e94ff43bc53f838d17053e561c1838714fd3e363cb83dd1eda1cb4397929926ad3df6948872f251d3dce2d683dd148e1cb4397929926293db68cf91fe9ecf549462e48eb8b4223aa7acd02528f2517279cc8d927b53cce1208b949ddf034482f4ed380424902764cc5718ba2f5c62a8755148d338e06c84be92471b143648ce2812302444918045173d0c96aa980d706491ff625283dd0ff93b1e27395c7004d3b1689f874485e3352c9d282f09d1b0f74648451b851a146a741c6cf0e4539fe09695169cf303849bd4e738f5a4f42738c26f295d39ae26491e692d7094436c896a9cbb1ebc70e4e4f8f8e410437c4e498d9255ea723c7a31e1d354e6a983449c7704c48f887432c3d389e09891f10e86140a70bc38d215537ce2218f109be31b4c35c4de5868a1d0c9a44ddb860e597a6e9c5b31b8d36fe2da92089b5b1eb48c04d958aea11626c9c5750315354e3a1850699bb04c428444c58a7613125edc75521552ebe2d8937e96eb159c572d00d14bf1d0c8f84a478d92494a4c8c6c92c95259e0f08206920b04c4482961e92bb16bc9cc49398ec61e2a495c7ad09661c8a468d3db0c4a5112422c5b90c2d0a0e1418d928d0b04ac4954681870a0e1c52a450f8d821cea0d5c385070e0e6c52041a5835615442b38fd5034a143a2e1c6510d4d143e0d5812b20161d0c39e8741267a4abc3cf873a834b06ac2b3900b0e7a2644095924706ea094441386a706ea04ac80583330b861a04923824f004e4abc2de85b50336069428790888b8706ac805801f267906ae805874302560dd480892470a0a06ac053815502fe10b488e41ab8256491c80587430a0a01342818375201a0ccc8ec819b034a1cf44c886810d0a009c1f281ab0b851f9602691b48f0f0e141c38a468e771adc35e82f324f1170e3ce86a7075a143e927897c835701344138256834b0dd4ac4900b0e8604ac0d585070b6a16743ce879f0a0a1544298961f2bb61cec1ba90110e7a26443a09247034a095495d86550122170c2878a7316ee0e343b0c6cd2a25143e3a3850f17b629c45ba8777224223622e1cc5d14fa31d463e8b8120f212842e180810d9a1d846a990c68ec312ec38c83b31fa2385a0d2d00b0e8604ac0d585070b6a167428285510a62576c39d873d1322491c120832b06ea40443f281a5093a1e1c6458be718ba31d463e87490d920f5c3b084d10c8e23444568c8d111e4bc42258f7c8f0f21143c38c772c4231ba3c3c93917b61d543c349398ea6) (ReplayFast.packedGroup 6 0x3db2ab5d08f1b2155962d7956aa93f46fca4f51999952326c8cc8cbe9d1b0f5c74654b78b62168c542549b96e6150466dd49b0706336a8c2d185062658e405d50b7a16e4a3aa18c2190246471c0e890132862591aa5ac2190b76048c8e394b703a12e760958b9c99ab16e40958219296a3352a5bd501296d53f6ab28d5307da53f2ab7cd270b4a2af262fcc4f0a7a317aab5c5a1150955a6128929b25760cfc1f183eb2a29559e1cd8a6a9beb09246b94b9d9bea4a6c1288b9d240e55941f695149c7b4a6c71e54d787363102a18c1230b7608640eb856d2acd33562dd82190ac61424a188cd49bcb39a4a6b82491bc9559e0bd95672a01526ea4d8b8aaacf4a6c128870f240e1d04198895f0be953de6208385170d4c7e2d9931e89eb16b427a47e5920a1f921aac35529ed2846a8a833e923328448ef8918aac70c045da555f849a51c2a9dc303170d241648292bd07ca2aaaa9bc3e52a29546634b811c8fcb53dc09887e51209525636685ad1efb0f547be53bfa5361b6432b8741277d516e1c5838914914efea2d951884a74a6c3878252a1af0e2c1c18a569def0e2c1c48a40973b047c77b85f50e820972176c2ed17393dce2a08f7281a3034486b5277817e49da805c53b201508260678208a3d347a4738d2bd277d389e95e94948c734af471345db8c7239c21f9c5db07e519ae34c866a89d301bc27440978e8e025a828c05120a11b8e2d886e29c13137c704551f819a5bc2032c1e100c90b9617296feaa0b1eb4b30420983c20822921c6d3248537d694d8df49def4a6c77b4aabaa0a04b254dcaab0a8214ec54d4101aa3e0e1c080551f94de0e14524534b870e2902538d34b14e2547a5b9cb73170a0e1461f4b7387120e0c5b9552d94b20e345ae552b970e0e345414bd597aa0e1c52c5521950e0e1c622551fa69631028f4d2bd23d154765c2838d1501546e1ca8bd8aa2f1024a8a54158b525052a85c04b07ed13e63a283bd09f255e2a81d6ad0d965aa2960d4d725810d561aa8904a9ff30441c78c68a80b298c1ca9404a9e3167c2d58ab494bb29742d785a114c1297660485a514b953b6a0183952785535e1f483e102523e0cb3b5343a68628cc1c68acea9a72af41c68bc2949f293c53b838d16f5293e1c28387149d53265d2838d15412a265448a770716311a53dd4c514f60e1452954c5870e0e345bf4a8987060e1c54454998b7a5262a59c5ad0b522ca29dfc1311c76587c12a93be8af713442e6857a9a53095469453a58b624e92617cc2f0a823042820c5b120814fd62d885a3147145ce2d69172a08316b482053918b5a4e42689c22103050b9e68982e6a7ab1d4c3aa8c18a767060c07a8180a72316c455253878b7a04c428383e907c253f41248e859f063a1299ec12b068946f621786872bfa52ca742c5670a06159c8de81289a2b4ecc68a4e3d84a60944a578de7822e0d126eace3d1baa379c74250b7a67a42da397c72f251d303e2d693868e5f1cbc3aa87512722303a764d3d51d914e469fa8c3298371d4460d485190a217149c854af8e820cc419994ad92be4922a4cc131293152962d494a4a9572b0c1c68bcaa70f16c455051738b622a8a53cd173270e2a22528ca7914a20e1c5be4a79871a0e1453c534da69a28d41c48a2ea94352845288389151552861c5838d171d527e2388340a9370e146225495826224141a0948387d20f84a8a54798b5216b4605412d867e0d1c0969514a8eb39fc1a254739cfe54541a04b5ba8e60e241c18b5aa8e72f541c28b5c94c716c453153c38b5a4f0aa22c12b2b2d50be1078180a857049ca8a4a638b52298aa01c5ad0b62297294cc5ad25314fee2d88a88a7c716c453253d1840642d260dc7530eaa306a9e2c0232bbd06a62e981a88fb705143ed5203a4060b329dfc24d1f054ec61f683e5004d389e2de81312aca389cab38502821f1dc408753af8b62168c55c53a58b462ad29c3c38d17194dee9bd838307122dfa9bdcb91070a312a5f2cb6b070a2f929b7ca3f071a2b829abc21928ea2f248e3534d871a0e2c56853498b6641b29a1c387070a28ba99ec38307122dea47bc7af075a0ebc10788f6a63b05a40b783aea40b192c902531981ea50ca98ac26f06bd4c16022804903ad4ade10a81d6a5631b345c852af8b5216b467e52ab8b5a16a467f49e98f360dbc4f452998b6228da929c6d929d93b5676a8b4aa353093412a8f349cf702ac8d44b259cf62c9276dc62f29e13af63668b849c5b38b475e81a31db520a69428828a4830f9ca1552378dd2465a0a3c14706b9489662f853b18c5485e1348caf0a6e328a555caab153d48261019506a40b13dc3a25203a78e0b3a8ffc1a50ae547de1269138a3bb18cc09447db8c621f6a8d0c0ad016e088a8c3c36b02fd45ce1c4838b149d42de5c68385188d334e85b8cd3070e0e345b75137804a006412b5135844252b268acd151a4d445e1d795e7220f05441ae50f389be44da877c23d0d75431e0be8181007a4ec2858c32f2161166626c85b520da03dc2cc50418b462a727d4c0a928e53e6e02381d69f2f1b3c373871c9f1b09748204a71871629c27b3c4d90e893b26a508cfa964b2c9429d8b2899b70e245bc4cd9a20e0d0266ad67f02f5334e1c590b6999f39fc0eb4c579ffa1882628c74f0b3e17147fb4c0781ee066a602c3911605))) (q (ReplayFast.packedGroup 6 0xdd4165834708161a949ac94f5076609441d793c916322c8c58d85412125102e1ba82cb06820d1c0d2831d04e6102c1288255021a545a205c4bb0d4e0fbc22942cb834a0c741ba82cb0d4a049c205935929ea0ecc4b5810d063a06941658375024e102c352935929ea0ecc19d8117097609cc8fa892f2d56425a497cb2116322c8c58f8b1b0d8a1504252902c88171a941ba833f0e6e1d0c39e87412a2a56dca7a83b3077219621d9c4bb07de1e1c58e8fcf1ec10b2e0d2831d09760dd41398117024e0b2c19d840b00f2029c086920304a21e6c3538787076605a484b440b8c6e4cb448b8fa5045a1a9ca7a8f690a32425a165c127067e0cc420595df00f201d4165810c8817102413943af9f9e00e218ec273200e1ebc139831d0eda24ba18ecdc906321ebc1ba8273021a0c740d2929f075e102c24b840725aa0d1c1a083330e263e8c3518452a5ab05440b48127022e55e4aea8fdf067e09343518da30f0d4a7e6e483750632043447b4713ab72538a18ecdc9063a0dd4139946f0e2612f4a868489034a16fca4f966ca3ff481c12887412c511c4e38984ba9aeb0e34040952884cb09946ba5097a2ae368a849cb23163e2c849a192e29deb18d448b4da78d9e1c9a48bd393122e009a6d1cef51b46107420c8da69b47368c20f8f60a0cb07cc84947b78f6e53f27e7c4a109462d2a7b4c10f164509ce139812306ea3da413983471f82085c1d54f6984e624047b48273152a47fa7b4cbb704e53b9e77383ef2ce245540988ae520ca140a5dbc375042e2eda7b1c48b09853bd67b18f69083636a2670cce5094a3382773c5bd07dd375610b909684e7069413943b58dce4bc41da8e8884cb099413f8dd49cb3090c5ff4d8d8e86136c094834499a357b485e95a293ef49fc1d64939aa2a56a2229cda10f0d111e3d58938874b3d3c7a284671c3109ee5cf902b22d909ce139827b0f5e0dd494f427b84e60dd41d295eb2b6a0dd413d43a584e656d42234273874a1ebc1ba845313ee09cc1d749f7874a114cb0e8117024e0dd43678cd1043a083c41389f71b560074964825699a355241d249f79b3201e499a913f2a8d114e1ba83a50f5e47bc36784532b7a427c923874106660cc4093965b2bbe27dc10e8221041e36ac35b84570b7d27de3d786cf26e60ecc38495431b31114e4fb83750f5e552410e820f2cb255dc0248117075a0dd436783190e12366403c822f266a4414aef8453244127de1ba86cf13ee427c9238b630e820cc40b48d8d26e61c24aa186b893ef4ab41ba87af0d9e552410e820f19a205a43c587391cb227da668c6cf2b86405cb2d874113ef36ac35b86b919a2493c99449e9a66a36621d2c375074a580c1d284478d4e0fd435243a5874a491c3d5931c805f00bc35c43f59faa19c491043c785e60a7a1d2c3c7074a1afcafc43c786ea3b9c1d286bf078e0bdcafb43c79dce0e9435f9085249e3bd4927818300924ecc1e3844722460fd412b80250c7a27dc4f49553005e36624f4c9e92be90f1e92780490da6092418883c71e0736647da802f0c763f7a1e3c0490da6366419d83c70cf53bd631786d1133645b2773c3a50d7e15cc3d890969b331ae435d807b227d27de3b594248d7f0ddc96a8fce874b0dd44fb83a52cb21a9c12a824d0d4a083caf29576874b27dc1d283770f560eb21d2c0e1249e1afc1d286a68d7f09446cc43a581c20e9410786bf02d2400caff86a11b334644ad146bfa02e1d046cc91911faa1afa6ccc6d304a2460c35c86a100f61bb418b4d8d86ee1eac1d949f79cca0dd49278d8d13ee1a9c352916d049a094486084469b1b0dd44fb949c878f18d4369922f11e20f1c35e421b86ee59ac10d4283850636646c682811de90a0e78182831dcd09ce1ba833f2c3a1cf49928272ac3b0dd43d783410e7a4c94b0e529fa53e57aaabbd0112aed37261ba8dc8ac3b404495683af0ae6083cabb50a5a14a0d72b09c65107e941660609058a63b4c745b142a79dca37dc1538efeac230dd4413560f89c60d1aadac3752b6955deabb817eabff0dd45b18fcf20060944350549dabfe15ca1fad49d07e915ee1c3857aac170dd46d055e58676045caf2505782021f0233ac67520ad09ee7e082f704f5581e7e0941d1cc909ce110816904e5580e956827a888f111c1d555ff8f620ebaafcc2210ae657de66683751ea957d66668e2f1ec6119c25d8f68abd70d1c01e816500d2037473255e58cea578e8d68fdf20ad111e0c0844722e957863b5835eab6b1eacada929fa83a4a7aae3c0c7041556e6025804d068d56d65b1816d068d56ce246861a9b433d3c6d0841b1e8956b669085cd1a653dd67ba8f3b0dee3da2ad4c129068156862d785a11575567e61a839b1911567607184c0a3cf13241a591e6a5230c0c5ff46418e96234c45983d90c821cc4948475f8ebe36d2acdc3dd20b5565e2db91e4956716a42d185b1156556462d88a48ab17329429b8cb0ab1316c42d18a4aab0b16c42d18a72ab0716c453b5581950216946504a059d5624542d28a04aaeb28ec2d28b3ca58b1b3496251f98f8242ac45891f8aa5b1b349bf50d78b62168c5304a598b6229625ead0d717a93bde77b952ca7df4fbc6065573894a3e02952c07900ea4a9282dc8af10f2190439884f2944f12943628db5144e4dac37f95e305ba078482d4f6d8a6e) (q (ReplayFast.packedGroup 6 0xccc19887ff041e257c5cf47ff81864fb45cf83cb12b91f7e3ba88df117a1f7c85591732532500c8bc93908fbf1f7c9a18a5122f229ea11fca630736599a11ed5ed0d2256c2061cde7018505be0f587fe82d71dd43e488d90d9a22bc6a58bb08187030c84f94de81874cf41a280c3213e049c31b94ed213e0424093823d222a3a24af692f10dce1b3c11f86911b660cfc475845702de05ac98b950b08924f4c5cdcd8f21c508fe3a7823f174a2e6c8cf511599a613e6139937e847f334c9bf423d973e1b449aa941919a250dc27c823f205619bc9e7823c9e730404acd8a4e8b17568c910829f0172465a1b2c6cd0d8a2dfa061d09f068a1dbc8dd91150186334c79c40c3a13e1dbc8dd8345222a18bc5cf874509f20cfc8248b9f26aa10ec21f86d10c5e059c1b293310c3e030c2c55115826644fc7b3458b8b1644528ddd33d068a1dbc093913f0e8a3b4c7ef5147815251aa738d1f11ce2451a895cdbd206d4366362934aa06f43641068045206d041608291ba8163029c05883272255449e9648fa3173d420e36a8697224d08ae841822a9a3334649cf852e820b04146658105293953fe08b8127004d1aeeaf486baa9fb1b1ca78c30305694e4e36393928d775c2435d50d983aa4362131c5b70322098a902c3312abd37d695e81310a0e0fa41f08df5004d38ee046927d1c75461636b9184a3331b148cc4e3b808a38ea6dbcdb7162139c68f489050c7239c419c92049b6f2c3c7b98b08957f1b243628b50954b4d2c9e4928f1b6e2afc5528f73158952b63648d40a697320c6448f7318d11f7e3ef8385269552761818b92948f30fc6228a47188d523e1308c78a8e71b345b5545b8b62168c55d4d298d1a58aa55fcc83070e2afa34ecd290d390a0e796833905050fd634683f48cbb090c58f44b786321b5c1078251096e1a5c92991cd0cb9514e13b93592c5d4ee6a298c129a0f4ee46835453a8b6307a4c8c3dd132124e612e833f049224e29f6d2c907da2e7a8cfc77311b221e4b3c86cd233e2ec2676c24d23e9306e368827719a20aa254dc6c50d9a2b821b2d4df26aa1a94668832118361dd446c88df11b61f1c9f6836519da2a6a9f6c7472792334c59293ed28a64a3aa2dc5331861514e3628b4b22422b82592cb25169a2cec2998b2ea3eb47d4a56542f860a2b3a9f6ca3f147628bcab98a3486cb2e7c1b28441050533b63a393c9242e33b4362916aa74f3e0cab849e99b7a27a29c9c30323494e0636686c517a54dcea78956ea4bb083492e9452a5b74b6c547838718994d26a4787c0a293125c8a4532d8b622b2298ecd211a0e316469e4039894600e2971cbab01022a9a96dc38b070629f2308c4a50c210c8ea8b8322a3331b2469d42e7a3320b9ca7f412987ca04a2836cdab0d712e6e8368b9a828f051c2f550e9804e115c87448eb9b3201e489f88eb004d16662cc8128a5ab5724511529f8e5a2c7a674c49b222915e62bc8f7b099633a294ad2950d861b2c5bf529596f61b1c6445225a44a14dc2a08c6ca50f12949c0525d808e40da901cc450b4e30fa8e2c6c90f312f36b4596a284f72f3413d8b9294ab1d24b25427b979a295211fc62f047e09ea8bac5b72419441e8b986dd272143be1ee93a71a9525768888f611b8a2574a6f50df9dfa179435b50ada4c2586438e49d99dfa2c6401289d8a14704cc5db4f39ad5a540ca768f38881718f42055093aa2245d21f6c3ed2a6d102e89f840b00f236627efd1ad1fbe51f281bc20d011a02a481b507989c24fb2354c6c50d923512205d13f0d621aa4058840a93b318ec4ec4dc59b8a0e6c86f8c4094ab0e2c52a506d979e150c5d2c6c917492e6e36486cd17350fee1e083fb222940b6b3282cc974b1b345d24fdbab4233e42d28aa69f9f5594ac04fa58ba623d2340c0230d013ce6a6f8be32afa3ce27b4d4df0a863d86a6e83912a352536366894c99c3128c6704f03973e1b44815873a8a0715a4281879d0f153726a2d951c979b0e341c48a8e976f3e0c9604b21882253ecaea4b1f8e923f6a58cc40f24ba3bf405c90ee93b31b3c96d86b6925f008c2da845720d9166622b8598922f27644f78a150a6627fa3b4d24f1e051cde14f802e8d03115c9a44659a20e0eaa229d2c71ca9102e31d8d991fbe1bc2203c45523890ece1ee8d0c84e71b1436486cd1799083e1ba820f2c0e57ac107c20f06ea09cc10b8123176e148c0bc43af825a09241279472841f4ab4107432392123bd218ec68120f229f2165c33b2359083e10795dd04e5083e139900705960c741ba832307660d1c9278efd22da0dd439b83410e260d1c35284bb04e60ebc3c3824f1b465454291840702f2083c18b43b385960c8c18e81a50766012419d8efd022e102ca1683af1f6a4882205c37504e60924943801f235a101c18b85210a5a50ba1d9c6a506ea0cfc20587370e820ecc389865886470b2c18e837504e61da422983470682428c3a089170d0e0bbc24c832302fe060c0aa970286471264177837504e6148c0bc80e1041e0c8c91780ba922f0dd41a3834104e61a9c12a8251252a545a229c2cb063a09cc229862d125e012419d824d04a24a5448b492f84e60dd419f8453034a049c20495792a2a4aec0864453834a0c74353878707de0c7425d960a88170cfcb46833121590ebea169137081d0b2e0d2831d0976) (ReplayFast.packedGroup 6 0x29c20dac70f021d047e061898114ae2f5452c801114ce047c66986d30eaa1dd446f88611c9631142108f47036a312474486e705360ec46d941b58eaa1dd446f886108423d1c4c08cd3117a4eec8bb83cb0db63d446c695da80231d543ba88d9115e1e5c3ca83dd22be3db47b98d4b1452191c82d8f472a42189c31482450022042e1c393bc80231ccc66986d30eaa1dd446b884711b2219c3cb879514d625fc62481b50216143c23b801118964f3413e91a494b328d41c38af294af248c2d88a59072a0e4452b4a598186296449185b12acd296636480c314b24dfa72cd5ed2c81354e3a391f8985f06945964bc38d9a2f0a562c3031cb12a962d69590925f042482d467d89b224ba1f4c6d107d1154e3d685528cd719ac33e415f8e86057a428d4b9237906de36281b68fb71b0cae84669a3624ada330c0cf1f7518e631687da8b3318e480645978b2e3b1a13ac1e304e90fa605c901e869f14ec9b54213894a489a061cac52a820d3c36d92ad0186084cade874f0356069436483e905f246949a58aa5073630ba1f4d24706ea19a48a283aa869f030c7a886d3069d0ec62da859911d60fa46a9434fa48e427c08b812711d61d0430a86b685ef0dd417b4213818644d43d791af07620d3c14d92bf1b1a3c1410792f30532084c86783190dae428446f88bd11b2219c3a786c9222a1b6c373930726164514282854d10a218943305135a5e60c6486787af0dae44d43919159248d44d610792f3069e0a6410990cf0db61ba435993070b824c2c06a914506a20d143a181cb26c544562ce807d0f5e1c8c24e915908ea0d1422587410d6d084e25993850dd24c2c10991d0a1b34b949ec8c50958b56f456242cd8da60b3286bc5ad07aa363a562c1a5255a030caa090d703561b4c86c8ac5222a4e0c1cd8a64a22b428446f87c7035631fc63284a51b6a1504923909f18a21b6c08b8127066223ac63b50d9a1b21b141cd8c34a1af0c641a792f32bda4ce486b4a7794ca0e6c53b50d7835644541cd90d715d944560d58aff21af0dd46c54ac5958a4e0c64450d38da62542816d29f2155030eade80c29f371b742ec44218a8a12841eb84209efb0c0c2274f6987ba191a79cc54521a512d65b4839b16f5039e25a806701cd165e03b807b0b2d2c761218b1c818704343b892470246030a2a9c4b30b66154a62fc32729524d1a29bcc5f0a6e5392781ceab09b254c2740c5ad0a863df273cc307285d05360a683609bcf04847cd45d58baa11548804621ab6618826c7c5d928ee35ce36d959899a3135c2a88e80841b18bc36886bd246e568a097c5bd002a04bc1064c57829605f2136c26d005d2ebe2d491e2862f1b14a3942cda1e64e342db84071c120c5c14c82cc8baf237c3e388d910ce175a1d8c7af06324bcc94683b094c708849f5470f89461dc491382f905a60b3403e908f2bda11e49758d8e843f16c423b42118422087c6d546ed8f5a1c64aa98c568cdf05143b745f58d9a2b522ebc8c31b6a0b9e225866e835706ac1de826526e206ac94d826514c617d43b8870f23d248144af873b04ca1dc40d5929b14c629eca3893bf0e1e17d4902895f0d4a47a417387b32b2e19c427ac61524410b9e3bc88d910f20f2c173810909ea3d82173c5bb0ef2237c3e388d910f21dc4387929b240a257c3a183cb0db208645d2964524be488436d86ed0dde2fa42ec84bf0bae0fcc173495d8dde23aa337c6db244118ce3b8895c84cb06ac13283eba87e1b643178b9f2092437a132c1ab253609942fa87410c6218cca7f834484cb06ac13283bd841e0dd4ab4426597e218bc132804b035658a41f5929b19a2538c08b804b2c524a6ca2594ff20560ef433792208e773da45f4426593e206acb148cd1240e0fac94d867129c62634b208041008e494c73c8327015246fc871826522210fae0d596290db24a6c3b886a507d60f8c6b9902d053653fa0d5c7710356048ca75837525920d149028a630e861cf41998b9f26aa1b444af8a7b1e061cec3528047174a16dc2c586ed232d2e963d081d704321eca53dd0430239298e3a086310c6651d20d5cbf10355290e3d692b28fff394451a41aba5921dc406141018a864c42061c0c30ffe04020d4c1a5181d04060b58a7b041e2e940d481ab2142236445781a50202290c7b992ad16f1290e1ee92de83532e9485088d9115e1d3c36490ab14860e6c86b940314c61ec40d44a43ab0a599c52187b103524d942029172974b1d3c5278baf21562e941cd86cd16d129ee9a18a7b034a4a62521c5b114852ebeac1839b27c52e963668b7a94f71d3c8558a518d9229ea3ffc16b041e2e7c1f183eb2a2a427a0b5ccd32d5244443668bae8187030c3ff816b29be0c7404b8bcf022623bc43f8a51248e4ab4084931d0736307c60990eb186129460898c8b18d631d41ee84c921ce13ca11fc5b30b2905ae0d2816a847b550ca28416ba9be030e11f8a510fbe491c06181090ffe1d0439e874302d608f45d247dfa55a4f220b5c20f0e9e05ac5d2859d2792303c89a87de974b428446c8f3926fd05ae85088d910f21e4c5d2816b0f921cc436684f307ba2ec2528c7ff047e540c66994ed26fd143e36786e70d2239ca11ec50f04e6294411e8e8894f71b3456e423f8ffe030c3a181a5025655c411f4a519faa143a11fccd32a0608fc9bf47ff8186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc348869b0e5e0bcc2db93ff03aa433c0c293712d5a537c3a786e929362a4c237884d07012a4e3a7873326251ba6a6f86e90e661b249e046e98ef22364237884b0dd20e02179c6cf062a0a0c01f933500920054117829f249e40dc179879d08621c8a397d67d050500fe18a9335008a012401f924f1f3e3a0c3d781410e5e05d496e94f521c51cbe74187a7062a4cd43ce8049002a40dc9ff8097249e08bc14f82f30e4212743d687af008a05040fd80b9050609045e193a90a561014549836b08de537c39786e987362d6a237c6e908dd2f0e18a93351d061e740248015206e4ffc117829f05e61eb43d787a726e236c2397d503179a5ab439793e516fb10145f1472faa060e4490b921d073651e2374c74f148e540c37494a527ca4aba374c6e916f64f945be46e987125a94397446f989a0e545f34315862a0a0c03c822f0d2e46544af953904c63eaa18ac2830d2e08bc92791db0e410a0e374831505061b9c9094283823a4bac2db8bc30d9e1ba418a822f266a00fc024804527fe0a7c9278f9f24721c8c994814103aa07ec35192f126e2112c2c8878725e6426414185312a062f34b568f6107b211ba141c73b0506438a979c33911e54bae18a811d0dd236cc3514bc3823a16ec5e1518d8a4a3f92374c6e91f0f1eb47414bc3a66a086498246eb8d922f0a374cf870dd21bac17587208dd33e1c741879d023a4cd498287af00f23ff439086e904293e1e741879d023a4cd49828f870172493218ac7a7062a1a54741c22f053e493c37586cf0e3d0c568c692eb041e1e9c1178315053e1bac741518da66a012402292eb256208bc8c6829ea5d702ac92652e58a764ed2967c6c3269145b689f86b68c3b132430e50559a52083a1f4d16d07d249326aecd5d20aa353a960c7c71ec911ae3a486cd115e20e445592df08d60aea95bc24315e14ac610c91c6a53f14a42928fd8908f236446b88911f1e211a949c7650f192c1e338926084db4a14136882895eb083c57a8b06a4d71e9c3504ec380620174b2480c71d853b4e7698fd8a4bf0a6416851e3a3c62b5c58583051671478e8f1953b196943d605c90f498bf554c62f5247815246fa91cc0ab2319478e1839562944312842518bc6940b04ac91c49f593960e444d349e793ea279c51087c9122b24542d78a0513cd40768088049049a478c4644ee18d161e2276bced70602407276bcadd060a2d42765ced71dc21bdc7655237962e0e44582520586022ffa8fcc2512345407e80f9010a3d3159481151e38c6205363b6950f029a009a37ad0a9284214ec37a8ff4a3bb1b1495851358da2530283ed07d20aa44d22c6c6d50d2e564c2c694db23b9476e35886b3259d46d636386dd236946f634c8daea3771b1c8dad29328c1381670294b10ca9467e11688289a17044c7ee8b1f0c4a342a66ac22d19a9456641395e6a28b1b4c22b8a6b160544d6b188182a22b16c4b1b510b8d9e36ac38e509f8e9249aa836c76b1d123e7cae550579f1602cc057807b00ee157487f879d225e4f8280fc7670f4e1e2c0ab904ea01b408c805c571041d3fe68ed8d5a9f77442c1b34f478d86502a79ac7a70d361e224c8c7490b5a2642763c6c30c813a3636e92a69cb31d642e38ff899cb16a42d68ba299c3338469f84a119c918763a4861c9c973f549784d8d8d9e41b250bc29b16051cb63968a16825f021c0974ce98da639848e44cd5aa1249fc3914c4b9cc24bc2624c63507692fee8078cd494d733a435b435386a6302a162c0c314d60b140da4b038b6e53442cb42c58246085c6ea8141058a3992535c63f036a030c0918375042e37548da879d2609296621a868687f70ffc1fd4a2791c222a446f87c711b2219c8f08a26859b09041664a5784221c8a32ec6cb0cb9260672c964292e3427ca159246908f4b946b989708f7755d42d5941288c70e6c58141b58c7e06d2210c20f0dce1a4474487af0d9e493c38f41b58842118c0da8011049e092412086c90e9e428498988d90c4622bc32383cb07ae043c3dd80b11e691eee4f18f34836b06d4210801104821b24a02870f99a640b2231c1b508421b2400882412792211a210c1a50d9206d49e4937f0022090485088d9115e191c1ee8463049e09249f2820f084248bc1ba83ff2bbd118e00882410d9206d485088d9115e191c1ee81a52142236c3a393c920ad0d6e373835a82030f6408041b5a55a1c3c008824f08c602c412486c9048206d45db810f07ae1eea0dac0110d9209043a790a111b222bc32383dd036a299c81641b5802209049e1929927220c1c0da470f80224ab41208cd30e1d118e95687ad0d9e118c9768e4b0b3a1b240088241108f40b43a7877511b222bc32383dd14cd118e3678e4b08c51c3e364902d0b624442231d2ad0d92004412093e508c6143c8b994a11245118e36480110482428446c88af0c8e0f741eb8e8d072a2fea17bc2f905ed1086551838718cd0ec6225828d0d7900465f88011018606acb56430fa7361de2122c3dd09e506d6364922708c648ca008cbf10021047e31a9530821716c4816401194ae030c008838b222100460618a570216295c0618bd514b200445338cd30da61d543ba88df0f8e22f446c88670ee21e5c3ca81ab1302047c6259179189218d418795ed053636340da92c1188a1ecc2528db51aee1b6c62196432016) (ReplayFast.packedGroup 6 0x3c0416e86db01be364406c8df7005601b40718ec114c645a47378ac5090a3c247d5813d0aea174c31a8e8f09761a1c7368689281e394a562c1dd0a160ee405e80a720a24c346c580e9253e47aa531c0df1b22038c7608f0d0a16039478082dd00a203646fb806d017a02a478785f1090e07848a6889f033e068c2ba8d191d1d285e6c88f0b0836467478342a98552510a4ebc7490d8623a24b5c871102e03242fc820b060e4cfa2f1c7a70bc5240616d86fa908b21144eb92ab12d652cc18189010ee21e4c50b80c311b2237c12088390f8e11a437f49d78b3a433a480ceeb12024f22155c3770556083a4b5c84519ca16744eb8eeb12d633c49e4859d0f264a5c38295bd1a22570ca5282410492046c9f28b5f255d25ae1628705294921164b58844942f4284775496ba6e24f22484c76729952116a3c839b072a480a393c6d305a6450c0438a1684cb3e8c13246ef89ce54c2374c535204d19ce34c820e8c2f1b1494345078b7a04c428344b78d2e08348ca41bd991a06f41c88cc884a7083c12984b68bcb1d24562452f8d8e3df21fbc5c5272a35cc87b41bd991a06f41cd8c38837b4dc46468ac9070e56f412081bd04a2350c36481a51a1506f6ade82412b8604245ab8369265a3234564838717a258c40408d512522351c3d780810d9a1e645ff881505f240a40de403f807e3a220b8c0c72299059e48486ee82b71eb40ad816702e24094108c20f17d105c6108816702b61ba20b3c1670c3205c41fb870905de49bc2248499077218643d686170b764a349a3879f108a37ec71e91052d1e0b421fbc17104221eb430b879f0e4e1a6c531836b29bd05c610887ad0c2e1e7c30c817107ee298c19f834102a21eb439382f506ba1eb4393869b29bd0fde3d6817104221cf41978f35075a537a0b8c1670f5a2114384934714c611248c983b92b7225ac1fb4167842218640b284e102e240441a082210e7a3feca6f415b8f5a211430c841702ce056c270d41d09c1056e20b83ef02b619ca270c16502e20d1a0b3c41704221864270943f02ce1794a1e41678d2a059c20b820f2ab1059e19f81670689138620b82110f5a211430c941d04aa138429790970c922c1c4648417041e537a108c7ad0c2e16ec42286190022324c20b941d0a5e0842339c4170ce60fbc6d14c939926298c1074c938f5a185c2dd861919261e7c3938c9900220bd41b5821103b2278a64cc5bb036a326484196ac99331dc43c392c90421324e30c87ad0c2e16ec0088291108a1c249a38c93041e464c38283ef021e0dac1d24c93a68e1c2430c87ad0c2e16ec00885b3108a298c8c9870519260ee4b474c93889218540b88165230519ce20b86710d450bd633982f524e9316e3e792f88a5f004c00f9327212d13867ff85e502b7368c583932725161d94270815b0a5d315e6ca818a98031cfc3a0810691a31d444684bc380e2463a08acccd0ae60452549c3b9232929ee0d18e1894d700fc53d4a4394d6164a234c79708d1140e2ae929286b304ac1ac850291eb1ea47c448cb8d8e5182428c1571e5921361bc945d172a0cbc7dd949711e11dbe3b186a08e5f0de47ca47218aba315a386c7631dc11c2e316868b0ec6509488788ca8e0b09440d54703841e326c1c88c5a8e03083cb828c988dd3083c0c943c9a6820f22357c7630d1e4c92337c6d32189161e3d3871e8b070db431a876b20223d446748b95009258ca2a8c24117e1147e2dd8dc68793083c64943598e86405a18fcbbf06022d0a0c9cc9d072231720c4c07b0daa06241e4819308b246549aa80b9015a02dc24a820d22161c8415e87af063d064e36a818906b21c8435786570dce467c28f81930daa0f240c483590e421abc373807b0daa195c970804d1c3a1e9c3ce8dcb2a5e1654294876e8a3f1b540c483590e421abc32b807b079247da0c9c18906b21c8436a83c90d5e195c0c9807b23ed064e25c818906b238743ce87a70326047439086d507921b9c357865725c216441f9876f133643942a888f4832706241ac87210daa0f2435786570972439472e807b0a3e53440c98dab04a24f5c03390e32d5244440408d7a8a3f1b547d1865686b34d5492783590b121c0cad143598daa18bc32b862f0312147c38686d507923e5c6bb899b0e06161c970804d00f6160c010952f295e0d64a7f954486b303d41a0835906f219ba2c1c07b1f45147e36a862f2a9d12e60c486d50f5a1c7424a86af25c2290c8cb446f8daa290a0c4c6e90daa46541dd84890c5e4d548cb960509b206249998feb07e71d147ec81032b7506268ca9355009a01ec1dd862f07e612e4aae818908de147ca9744b98f5a5a1425c446f891246548cb86d50c5e1ba4b0291d9232a1b5431786e92c0a160c237919500f618bc36a86b9274604a2374c42723290186063806087e746542c183f308df1c2c8c043f3816a4d5431786d50d72094492643b5a0e63f043914247844e091c13e965086a316f48ec94a30a12137492e43158e0a1c02179c2f318961dac31a89e3062a30047b38db2862b0c541da431b86360d421dac6350ed6436a18ac4d71c950bce31a82f31d121b9c2de83b52bda51b44288721249e51c2179c6e70d221b3c80790c483ab1eb48f7879f1f0e1a5c348803f226e12cc3d693d700f2493c07387231b560fccb84403f850609041468315266a)) (q (ReplayFast.packedGroup 6 0x1f443ea881d10ea019c05083a12b8d0a5605380ad00ca02ac33a8ec124ca3c044398d9100da014407d80e31e1602f422f84671e123c1c1dd813d1d1e0a54789848105ba4be43e581e510b90a5603280e31e16117c78484671e0e0eec09e8e8f014e02b405586751d82499478088731b2203ec3598eff05ae0a941bf84ad052919d64398d9100561464786806501f6038c78585f91ef21f4440e92811d1e228c783845f0ce9228e07184671e150c2e1858e5290e7038c78580d31bee21cc44dc4671e0d21ce03280ad077210b4206918d1e2121c60a98e6e8cf73a3c33ad6091e1114861d0951f075626aa28cc065015a3c4428e84350cea3f2a032c0e31e1602b478780650bde3c3478884350a3219d42094519886a148428c9088895b316c41a42fb82a239ba04fc7cb25f1019603282fb1e12027c6fb80d70959027e787806505f63c2404f8d9101ba12b62568f00813f0bec78484ad1e02038404f44ad85ba0b5c78986b31dfd027e17d8f09013e038c785847f01f602f40568ec110e21f2c3e887d51136207443a84ad08ce185478385750ba2142c37095e9239e3c4c33d8f0d0b22569c0d18e8e90e303ec97c42fb81c63c2c22f845b1bee3c1c06b8f0105ba0aba032c0e31e163c3c23f805f1bee034c06b80d51e02019c6c88ec101c63c2c07d80bd00a221cc43887cf00ca000402e406781f6038c78580bd095a03443798f131e2219c4b70405f81c63c2c787847f017a02b4036805f1cde014c0f587eb1146119c22f8f071e1218542ba85d10a1614348e78f0c80bf01b40718f0b1e1e02f405680ab014e019c76080db2e0636447808051031a017a157c2fb1e25017e01580fb01c63c2c05e87cb10e2017c06894f308ce3c4c6be8f0680cf01b40718f0b1e1e0abc28589d100ca019c4e9c45f1e11019e0288d9100ce3f524e8c0fb01c63c2c05e87cb08ce117c7838f091faa10b4afd8d90855f3c3c0f0806d01c63c2c23f80bd055e07ec07d80e300a2364403389d113a6148c30c40fb81c63c2c056841701f63c3420f84191b223c1c78880dd01a6036c1dc8d7d1e0237dc760840d1e2617e428582dd15923c3c56281e11fca285c29380531cdd2b260718f0b01f63c3420f8d9101ba3c0478884191e0e35f478982dd0902105c05683b9081a142c06d8ec10bf2034c6fb806d017a02a48b48e6f00a60774531914d08be394c1858f08958b038c78580fb1e1a1064783841f1b2201041dc80a72a1e036c76085f901ba18641d58bcc81f703ec7884a1781c63c2c23f806d017a0abe44f845f0aea185478440fb882e038c78580ad01f635f43388a171dfa034c70740fb81f60aba531c1ad20ba561a165c7a31e250abe7238f1281f7038c785841726da58d478380e588b63c22071c2cb1e26039478080df1b2203646fb80e322ca53cc01580bd00ba105c6be867114c63c1a071c2cb1e26037c6c880e31d8203646fb80e51e02127405e80fb082e077c2218f0d055e394c3f08f071e2219c4531cefd103f118478447e189fa0ee4abc467fa66a3bfa306cb071e21110e20e8f0705f735f478840fb81c63b040ef87cd0fb2037c6c880e31d8203646fb80e51e0202ac07d8e53035a4bfc8e5927715923b9207dc2fb01f50c2e0cf81a31d1e03dc98742fb85f61f343ec82cb1e26037c6c880e31d8203646fb80e51e0202a43598eff24ee067c0d18e8f2766065207dc0d91bee3c2407d8427088503ee1658f130616008c07c80fb1fe50c2e78482fb0fa220741658f1301be36440718ec101b237dc0728f010152183418585ed25024ddc747819f032e11848dc95fd1e0d1836a798d7d08871184783430b9e1a0b2c78980df01c60c2c7868ec103022c6c29585f11e1d0c2e9308b07079219fc3c68b1b0a762c8a17dc30b1e120bec221430b817a12740728f0101b237dc0718ec101be36441658f130a62077c1578e53085e055c73787cd103e1f2c3fa802b015a029c1e08fd51dfa4c9c7f5850b0a3219eca7a813b01f2003481091311dc90bee0718ec1017a037c6c887cb00a2183407282db1e010abe3e8881d0f9a1f643e580511ac606b48e5961b040e081493b82af0b520bec77f86b31fae183478442cb86163c3416584439e1e181428e8fa88597039478082dd01be364402880d91bee00ac03680e31d8202f424381e10fc621743ec881720a20b2c72981ad23960c0410242cb81c63b040f080d91bee01b406f8487017a039478082dd06163c347888443158a029c02481571cde1f8428585190a424c347ec80e90596009a3f0d6912c320f0c19d8fe28617298c78380e51e020b7406f8d9100a203646fb802b00da038c76080bd083a3de43e5830b1e1e121c0f0885c861702f407280df01b237dc0718ec114c63c1c6c8802b083a3de418587cd0fb23c0405587e11d1e068c93b808315933bfc150924c8fc31f2c0728f0101be364402880d91bee01b40718ec12a3e12147c28f0886171f4c3e287cd0fb21f3c78082dd1b2201446c58ee525fe1f841568e5308c2067c0d1830b1e123a3c0fe80f722f64dd42438f0e958b01b46c8802b1b164142531c0e51e020b7406f8d9101b237dc015806d01c63b0405e80ad014e109c1dc95fd1fd6142c531936d0a4614647878e6f090e0784828930d1b1603a47ec91ea94c757f42858427015a0ee47f58fb101ca) (q (ReplayFast.packedGroup 6 0x1f2c3fa82af1d1e49ec285822283d307a473781f9092e14ac2f4420b9bee00048c441e9801e07a46c8820988723c420f4c135031a07ec0e6c057030106360078169886a3c42079c43f1e21038e8bf968c81a7000423391891bed003e07181e9001e06347838001231237dc23380f31e15003e071800f031a3c1c0b48f0b006a034c0cf81fb000207140e68e8f041201bc0ed870302da033c0008d9100a200c4b2495950f961f441cf881d040e127c42e82d505fe0c9c780420993d624b20b4c00122b503ce000846128de48e48388f08801f038c0c68f07025615cc0b4816d1d82364400786f301e6038c0c68f070002034c10540f38062031c000805d0faa21d4105851d11da3c3a007c18d1e0e038c095816d1b2200c40b48ec1018e055c73785730a1614c44228109041201743e587cd0fea217c99788d5001e03cc07d863f07be13c425d887f1e1623843bb8ce08413038c0c68f070002034c7b18f0a81f71a9c78840e38256038c7868ccd041e0d9c11b40e3831a3c1c00080e301f6082478584e30447116c7848493275254442f440fb81c61dc4786818d1e0e0004285928b0f4e1eac7e28f0b083203ec6c896490f961f443fa888b0a9217e42958ec11cde07cc93d8223037e3a3a071c771000208fc94587650f4e038c141c4e31b21038e7878f0d01c617bc25d8f0a81c73c34787850b031a3c1c018841d05063b042a48151111239bc16387f501c50a0e2f8888d1ef108fe0c68f0700023f54784823b88b6082e8ad8f0a84131234aae93a903f2431a0f4c1691d810636025812b22ad04feb3f818081ff142c286840d092e3c3a06bd6490fa2222c2a3845b0a16035a07dc00109c503e60a98d9081c749ec7068e8e81c3054476040d79faa3c22069c41b02da364204fc4331b21019e15082a5055a3bfc1418ee480cb0594760405f85de1254892402b82ba39ba000c0651bee034c6c8805101ae3c040158f0f00ce3b040f080e31e1617cc02f847f000203ec05e80a901c23bfc04f82c11b1601843e587d10faa207443a920d041623b474782ff11cd038602881e10be611fc03882d72646522c330881d0f9e082c1838060813f0004055809e80cb038c78584671e0e017c0718f0b015a117c032409f84760a7a033c0a9015602b48e88df700be038c785846708be3c1c032d1971e11017e000805f00ca3a3c0338df7034e394c0d18ec101c2036c01587430b2a1e7411f93330e7a054419d81691b163c34aea878b1649019e01580010e8601942cd8e8f00be029c06a8ec10342394c02184572a290196000805f033e491a02fc0671bee017c76080e11e02036c6c880fb00ca239202fc0671bee00ac78780e31e1617cc3d1845f1e263c2435982e100bd019e0718f0b00563c3c23f80fb017a034c06b80d51b223c0476080510be60eac1d082db0412205c290818d0c3e2702015c0fb01c63c2c0338ec103be00ac783809f1b2200c409f80ff1bee019c76080f91d1e06847298043000200ac78380e31e16029c22d8f090782545207cc02b1e0e038c07c80011e16040c9ba80e481ff00ac78380e300ce3b0478580a901fe039207cc02b1e0e038c78580f9033e00ac78380671d82077c07d80e31e163644018813f88ce56546fb80d707423c0204fc02b013d03e6069803588ce37da015c02b26da3c32015c02b1b22034c6fb800100ce3b040548035033e068c8df8e8e806b00ac6c880f9077200d207cc0e31e16019c76081df0bf200ac6c880d31bee03747808065238100d60698df700021cf43a180a7006a00cc7728e5301f255fa015c06700ae00ac9b6818081ff06b418540e7a66e3a3a015c001005602a407f832f029d019e0338f07014e02b405592651e0202a48e88df701b63644000873d0e8603ec0718f0b25f21f2c418845f1e120eec09e8e8f00ca23940d38e5301f2012c013902104763b948438efe80cf02b405580a923a2019a032c0010e7a1d0c05582a1054a0192015c00101c63c2c285802b1e0e039c6c896490f961f443fa881d0a3a14ac7868e6f24f63a3cb2681e90206394c09f8ec1055f383414ac58f01c904fe2fc937708b6067c9ba8f0881cf00ac04fcf0701a6019e4518df680cb49e477f402b81c63c2c0158481055d00ae05680ab014e019c6fb802b1d82036c9328f0105b601940f489d080cb3644028806d01f602f442e809e805707ec0158d9101ba0eac032851d1e1901960158d9101ba3c041d082db03be019c6fb80fb01c63c2c2fc806d20b226fc07389a88057077c0338df700da142c07d80e31e1602f4028802b0a3a3c342fc80651ef21f2c3e887f510ba20741c9928126ee04fc747819f238639ba033c0fb01c63c2c05e80d301ae03546c88f011d820e840ef851d1e1a3ddc4b580658bf243ec7bc400181f6038c78580bd00ca146478688731b220a546fb80d701aa3c0476085f9095a019c00086751ef1019e240847d1e263c2429285291c99000600180011e2612b428580671e0e0a546fb80d51d82035c4398d9100ca03ec05e852b1afa39bca7a81dd1e3900060018001095a142c14a8df701aa3b0406b8f0100ca0b7498689d18a5639ba4b5c00100a2077ca8f896a8ceb1f4440e9094895b019c78380ad077210341bfc42b1e21019e28c8f0d10e6364414a8df701aa3b040718f0b0bf2035c78080fb1d86) (ReplayFast.packedGroup 6 0x3c2a020cf0b11363c2c4e983b904163c343798f0b001e394c01980671e1e17bc23f90ed1b221854020842d2601019e07083b90002019c0c5d2f90c2a04f40c5420b9e16119c783845f1e1203ce079820a83173a3c2ba818a841710a47ea4209801e394c28585232cae39ba0f2cd911dca3c046c590c282df00048e6807b07760ebc93e40f381e60eec285800f1ca60384b1a85231e1e39bc0f5953d1fd21f4497c816f1b2105960078e53035a17cc0b2416f8082360a070c417000205bc0f280e082df105c0008f0f02de59fc104416f882e0eec2488feb1dfa3f5400780010c2a08d42ba85890c6a0fcc0b78f0b2ca612f4a1f92b507dd05be285800f1ca6127423f820b1cde12840b7420b882e003c29180ef246a01041f842099b22079420b8efd07763f5431a80010c2a54d4999847325060fc41f7879f1e160134af7899b03561a2467041e5882e3f5400096351e1a107c7858fab0b1e54d4a86418b801e394c0d380ed0f9620040f2818a83c712246f99004831b003c72980eb035a00cc8a795868307003c72981a101da3c340c1914b1b22063478341cd801e394c07681db100a58040c541bf85de03e4780418d8776010421e93028307003c72981db22c23c2c0c180c72b4e1fe478795ab1e0d060e0fd800f0a6205f207cc0cd2219010e02183b906fe035e20684971e1e508c165404788be0fc40238df681a7003c72981f903e607dc7378ec11d1e068486640d182e63642032c45b1e1201860b48fd48087010c7838f0b08b63c242b68fd48087003c72980431cde03ac7838f0b1e1a01846c896490f9a412c9af406184123c1c7858fd501c9010e02181591e0e3c2c7868419001e394c27685ed00023644b2480d70faa112443a845b1e1201ec24895e9224a19c43488f1301a2344c78082eb2c820c82021cf071e16003c30c849703f2010c2dd81d1052a17aa021cec11e0e3c2c7868419001e394c2768183008608245484043801e394c00081ad0e3637da007c00f01a639bc0328f0700c23c340a98d91083a03e2007c0010086003c8c48df70fa220740698e6f0bda0544760928123863a3a069c11700ca3c1c0308f0d0002034c20b841d0505034e09a818d037e364401e80651e0e010c00080690866034a0dfc061039906360328f070086003c0c68f0f0c16034e0698f0a831b063474780611e1a1fcc7f487d1044603e602180f8831b46dc0c68061026a003c0008619030200f43f3418d826a01947838061008600049ba8f09031a060401e8069086604fa0c6c0651e0e003c305813f88b63c2a09dc0311ef1019603284ff07720dfcabc40f9a5f2082a032c0651e16109c245804b001e00043fd8dad097d01960328df707720184021800f08be3c2424886151e2210ac7d2840c81c359fc6c8406180c203840328df7103e003c03085571fa903863f08f0680cb0004021918880c315b4007404380c23c1c0218f0b00ca1854072406580c23c1c0218f0b00ca37dc0e48ec1038a3a3c0ed800f0bda067c067820710361f3cb248d911032200c2ba960d10e1010e0308f0700ca37dc0e48ec1038a3a3c0ed800f0b76067c2f680010086364401880c7040e206c3e7805d1e22105c38a9256808701946fb8043001e00042458433011a4c8425f406180ca37dc0218001027600040308067ad9e3642030c0651bee072476081c51d1e076c00785ed033e3c2c067820710361f3c2dd800100ae019c03096151dca0b24911924522fe53d421585c280cf0ee47858417083e3c3427e957880cb003c0cf85ed00ce3c1c0328d9101c23b0407c8e8f00ee04fc7858165082e107c1dc8f0d1556339a0b2c0bf25f206343e88f0f103a259a09fc0671e0e012c000813b884e122c3fd811d097d03e6070807d001e16ec9d640e180ca019c783804b033e003c0df8e8f01c20bea077cf0b1b22107c2918f0c81c3078c070860b0c263c3c78687f30fee200cb0685750aee3eac78440e181de078c6c880bf00a201b47858f1101f21fd4070813b08fa142c784842b1fa903e67858d910f96117c97c8f09082e107c1dd8f0d06523f52070c1e30fea200442e90670732487a032c06501c2003c0338f07000205b40fd8619085a45a409f40e180ce3c1c000816d087a054c0b2813e813f3c4c16e8f0080cf019c05f80c100ca3642033c00f013e3c340708e6f02da00dc0cf85ed000236442338f0b0c263b040ee90cd2382206c3e792f9082e3c44245909d24b6019c78040e1847e027e1578e6f013e03e4747800f0bda107497c87d1103a4a04070409f88ce1184785809f1e110abe29882af0a161434787800f026a119c2308f0b1e125ba43058180855f067c2338f0b08c23c2430a8575013e3a3c0f18414813f1854245819f001e00047c281bf1e1e3b046e98fbd013e12fa11fc1571e1900d616a80ba801f00d4007823788623c420f4c4972751063697c87d1103a117c940867a806b00d4783837f001d00d60c68f0d1e1607a478782371d8200d473781531b2208fc7de4035819e00d474780ef216608fe0cf80d2806b034c0e28034846f3c2c0f48f0f08fe063478685ef02a239bc286823703d63a3c70685750ba2059444e8d910f9e592211bc1e91e1e06347868f0b02a239bc3f98fe90fa25924111c1651b2107a60f48ec102ca06340f48ec102a239bc7858d912c92)))) (q (q (ReplayFast.packedGroup 6 0x67c8e6405d885a0172033c2e903be010c78680331e1201cc0078e53079613b40328d9100ce11846fb809508b64ce478585090866273205fc4611bed025620b908e80cf00cc784807300863c340ef82e900ca364403380cf01823c2c6fb807ba0723c42033c0331e1201cc0ef82e900ca36440078e5320f61f8c8e987f12102205c2308df700764ce4a80819f054203e48a58f01001a499c72f8efe80cb014420e80c7207a04ea02fcf0d001e105c20c8f0700bb45a40be404380863c3a02dd08f1bed001e0078e53035a001a021c1fb02d20004007805b0a3a4db424b840d07860174b8b804280bb147424b840d0032003c000806921e205e202dc4970c0a10bc25e40458d1e178a019c05f1d8200cc6fb800f1ca606b402d8006806700cc022851d008a017c7608033001e394c37286151faa3e142ba84371d1e4cdc6c8404580be3b0402d8f0b019e3c3c0f085f300ce081c0cf93391b223c2c0228f072c921f2c02e80650065019e0228f070066206c40b87cf00ba59246c884371fa9018699c93212a01017e01981e300663c2c02f80608057003c72980eb0055017e0228f07006601743e5964901a1017601987f50a3a0824787405b80ba00ca022c03302de03cc6fb4033801e00cc6fb805b00760114783842d04690116033819f0782124402f8e8f008a3c3c0f3800f1ca603b4786914b0fda200462b4067806637dc02d803b0002022a02dc0451e1e00cc6fb844b00b6019a022c493001e394c02f8e8f01da00cc6fb8f0d000201ec7838045011e0234a80819f003236448a587f908b21fb404a857522cd01160078e5300f63c1c249805f1d1e00cc6fb8f0d00020a8405f80190076011422c8d911dca15d420e93371d82233416a82991dfe08a414988350f9e5924033c0671e1502fe03d8f07001e394c02f8e8f01da00cc6fb8f0d0002022c0cf914b0fda031476081cb017d03160078e531e1a017c74780ed22961fc40e640bf833e3a3c007800103a2233414c918b1dfd01ee019816f1bed017e07d80bf1e1600cc6fb8f0d0896003c72985ef00b6038407381c11d8207841e080cf040e206c83595af1cde07d407e80c500f6000402f80ba81cf00cc6fb844b017e3c2c99c805a81c300cc6fb844b017e3c2c81f805b9b22032c02d40bf806637dc22580011f0a3c3c30a8589017e067c99c934f1b22016c06480c71e023b0436983a90c124de205fc6150b2200cc6fb8f851e1e3c3405f953303de4ce49738ec11b223ef478340bf8c2a162400791d9000200cc6fb8f851e1e1224786844b1ca641c405f9339269e4b9c9e38d9100b63c1c00880c909da2a9c78086d3248a59a493840bf8c2a00cc6fb8f851e1e01ec22581c129a23b040f083c100be3644063805a80bf0b5401d9501004e0a8414c82251ea23bfc14994c3037d00ce786800f1ca601f4019805f1d8203040d680e9000e3c3c05f8e8f0b1e3eac78384ed01c239bc82685ed21c90386ad291c721c902fe02f8ec1001e394c0d680071e1a03b40ed81cd0fe2452c0c18f0710323eac4018d9280bf112c02f80e71e1e3644786800f017e3a3c0708007033e56940bf40e18c16439205fc3c1017e003c72981a70ff2062c0708f0680bf000402f823e81f73e1478740ef878212447ea8feb01de4dd4163819681df3bf47ea807b004200540818ef481d3112c073800f1ca600040d6800700bf10cc02f40e79b2202fc02d405f8922185402f84be80cf000411b86150922595402fcdd3097901762488001085e3f542ab84bc80b73c34784807b001e394c6c8802d00a2000402d8f0b083e17bc23f805d0f961f443fa888b2b5e39bc06280671e0e13b42a3850b0c2a15d48ec805f01760b542e7804313c22172062c4911e11019e786805b1e1617bc6c8841f08fe003c729802d00ba1f4444590ed0de6465c8ec837f0505017e0078e5303e207d40738ec080b7016c00090351e21016e2f68f0d001e394c6c8802d00be016c3e8888b018a3c1c20e84ed00cd03160078fab23b2031425980410d9e581431783ee818b00048848f1080bf36440078001018a3eac8ec805f084e594a062c5ed1e1a003c729802d1e0e1074276805d0fa2222c033c5470a160f04b488f1080bf12cc02086cf2c0a0fbc325968c808336440208ee500021bcc38c87071e02362c78980c905ba31cc3e987c520fe0c346fb82a124f9010621d80010ca2017c25887ad0e2201043d0405f8ca20134007843b07de59c48aa8f830ac203ea020c4bd0b720fba003cf11000e3c0411f8d9100ce0794026800f1ca6088c0768e8f01d639bc328804111ca0a84152867e8083364402680771e16105c20f80ef07720b8c7868411202613dc7744007847e003c729822301d639bc0338041052a0a84003841701de0ee4a16840c800f08fc6c8806703ca01340078e53044603b4747807701d639bc00380e91e16031400092f908be1f3c78483bb205604f41178f0f1dfe11fc0b28ec100be3c4c0f68bc283cb3c440f2806700023efa0f2c04103ca0a566c8800f1ca6088c0758e6f01da3a3c785807d11ca107c786815d253a470a111c067001e394c019822301c208fc6c890cb25f10796150807d00020794a5f82a685071c0c11a83ef1faa1294026850b0356152211fc20b00cd08d61dd93010c29088e4e98f0a84170004b6740679136) (q (ReplayFast.packedGroup 6 0x3f7a02ed01f0ece47e402e878b0f1a1e6c35092a5109a468c124824f2022045c19787672bc50176808832f0ece055c1b04007800e01741a940a5860e1b0cabe882b01475724142409fa8a6000203dc6730435016e97d95ef009a455a003c00719f6340403082c50d92302c651884500b62f6a003cd01000e1c145d140619a0201ec65180071746018402d8095908a248a03dc07b18c60e1c54f832f28c501ee0038ba300f633fc04a8cfd06b6083a04acd010ea2001c5d187052b7a33ec1208625262501ee0038ba31a0201ec36180618e0a33ea003c845013e33fc3638c63070a0184003805d80ba40346514007812a027c67f86c7108a001c3e0805d1946083c60587470e92340467d82ab18361a64a9f8d64800f0174651820f18160a8446d88b125723404155837719fa54fca2993fd0d32001a04fc8451652027c67d86cb0486028c68080952059028e02e8ca306ee083c79a876706a5027e02e8ca30f5e1b5404f86952282302c155953f2c7a001a050c20f2b7a0da4688802b19d9027e680874f108a1b348558095870a318a045c51b1f3101ee422937e80c34dfc680405f8c4a197202ec39118c5016e1c18c62808f0e7c67e89df13c233fc36186dd00b6011c68093e527424284a1488d103da237c16c827d1c9d016e6dd8b28808f011c12095bd06ee302ca29953f0001011e3d58cfd0fb6288c1b8953f1815001e1bd8377000d010e23588d8808316ec008403ba6aa4b2480e4035aa622022019c3fd1f4500b61ba802b8046006c01095de801f37b488840018002003c1bf8f06801f00040198f0908b608dc785400782d2000601a8d91000e3b040198f0900e6003c729800100563c1c016850b00763c3c2418041083a106c7888f0d1e16148c24586131cde130c07581eb00861c6483480c91e01010601d8f0f005a00ac78380351b22001c760804104123fa43e8964919be3c2a020c02d00563c1c01a80071d8200cc784800f1ca60004786923d09da05fc29684611bee08ec47a821919ae0a44008403b805a00d4007852b0a3a05fa016c03b1e1600b4206801900563c1c0198f09000211840458df6807700cc784802b1dc500b60158f0700663c24245813e80570ee4015850b01ad00ae015803b1e1600cc78483b9005a403c023402b80763c2c7888d7d1e260ee401a8d91000e3b040198f09081a0f2424b841f1e1e3c34015815d1cde07ac174921a80773c4401a80010916456c02084be806b082c78380331e1204fc7d78f070866016c019881e805b001c76080331e12116c783845f251a37da003c03b006a3c2c2f980cf000e37dc02f8f07000247340cf805d0b8207ec0198f09001e394c1dc804709d616f488081d1033a39bc826802d2ad5017e01a8f0b0066039202ec0351e1600cc7848ee3082e00d40038df700763c2c2f981e1001e394c000842d1b22031402e403580c210bc01a8f0700663c2405f806100be00cc784803b090607840398001012a148c1048e6f1fd2014c03d80a4812b458c00c808b891602548ad84bf2446022a04ac821077d01ee063956a80c300cc7848073006a3c1c01d848303c2017c78680651b2210cc78680331e1200ec01a8f0700e6120c0f0805f00ca3644000848b08c2456c25f80611bed017e0008f1109164274021c7190e0e027a01ac1fb001e00d47d78178806b010c7d78d9100be3a3c03b81f5006a01ec786403580a200cc784803b0906078403980010be2122c01a817080f7148cafe405f9b22031c0078e53005a014402180331e1200ec24181e100e615dc1e692f5100e20043ee80a5102e0b54102839f05fa3c0487093d301c60a840418df680bb00b47bc908d26ed010e0078e53033e06b49738df6807707ec0198f09001e394c78780431e1a00ec23e84851e163c4c02e805f1b2200b47bc87cb0fea01ec783842722d20ee473780ff2b0d01ee0fd8f0f008600cc784803b08fa3c2c2428f1300ba003c729805f1b2200b47bc87d1103a1f2c41880a108f60004230844d1bee4cdc03a8e8f03ee395c05d84af1dfe06fc780819f210e4f1c772405f9e1e010c0198f09007611f478584851e2610cc02f852b0c19017e00792cc80bb003c20b8f11160e14ac0be403b80be3c4c0218f0d0076110c6c884171e1e3c4404a8b071bee142c295818d1cdd00ee02f8f1303be010c7868f0f00663c24039800f1ca6000401d8d91005a031c7bc80670f9a1f4416d82e10fb220747808e570146034c0fb8df70bf23a3c15f8f0b03421fe45e48f068077017c78980431e1e07ec0078001019a017401d82e100f6395a02ec0431e1e07ec0198f09001e0344785805d1dc503460298e6f0a563c340078e532b5610cc8b18f07251213b44e640cd9e1e010c0fd800f019e03040668f0b1bee3c0403a84af00f707e40be403b80be3c4c0ef80431e1a00cc784807300021f8c42e87d9102e028c6fb803b208e077c0198f0900e61f8c3ec885d102e028c6fb916100f63c2a051c1df001e394c0d68007239603e410282a11e020e7c051406780a2039a02fc05f1bee001c00780671e0e010c78781fb2b5605f202fc0671e0e010c78781fb0002038420b805f1e1612340688bc881c30ba40ef80331e1201cc0078e5301c23644028802d018e039e81e8f7881c3019c78380431e1e07ec007805c81a3208430184bc818b) (ReplayFast.packedGroup 6 0x3b12143c3952bba2bba104d3710411077e2af8de480731b9c01c40f983be03e2141c755272509f685e82a884cb0dcc39042458ea64b9211fc6d324bd08f61b99056847716b412242378b7a37d211ac9e31b19023e71d808e845313943404225a6e22fea111c15b2a09051e24d81468417150ca4a42098b7650c2103d37129690816362844e83eb095467641f18c760fea0f5c5ad21dd079e31a840a83cb1b3c4ec41e3809a584a0edd2ad039b301458a41bf8f52181c0df41cb88c62bba0dfc74d0ade3e2caf8861b212611147e490c7002a07e40a741b38e0a2b843a38a3f11b603a20d6c379120905961bc8b6080b71a2c36a940d02ca0f9402d419b894a2eba0ccc36d203d065e3448c48831b59e400340398c6a1e9c367868f1f2e00e438f418b8eea236446f88390f8e22fc28d933a830719dc1d886e282ff0f8c4d14169817211620aec6c711dd041e367811d0c5e29ac96884b680b3398c79d8f151b5238bc76e81ad26a100e6aa993d2805700e402c8c45020e32140158c7f058a570cade90a10212090446c88af02ba4e3c0d28007108a1f242028c6c82bb01646228107190a00ac63f82c52b7a04feae1836901431ebc045d159214900ae0158107190a428446d88d901162de4366874700b231144cb9371034a29d40038845014245c4a628e508057041c64281ab049a095402c8c450072265c09f8c810d1a0dd4015895f232903a61c680e8827f041c6428afd17be06ac1268059188a197c1308277026b0dd4000410780b231141558c8106ee2bf48068bdf016f514c063408b80721c141288c850d324d5202cd68915fa0e7c01c8059190a428446c88e31072216c0458c7f03561c141208b7919b60c0485a86cd26fe0aec42281b3248229d2045d37114ea0e2c57e8059190a42845f8824106d60cbc4cb808b16f240444788109025618eca2f8007108a1f24636408b8602010a02cc03906da01645ca824122a631fc01c836d0ece3cd4641832f25aa320202ccafd00720db43b38f3519060c1c1cf95690d323f4201cc08b190a01646418039108a05fc10781ab04a22de466d919a80b32bf40458c850072549462a810719021d443b988d71102237c45e8861105e236443c80b7108a001c4c98995027e31b42b996790dd23fc428983cf07b603ac0f58059026a0a1c212828b05b2096c23f8eee826b2f7c09a810900ae461a02cc26124160a1c142866505ba121c02c862b20bd04fe62a95dd027d041e01c808b190a2114003817f132e50341e5939918da083c4bc8168811705fc0458695020e3204b1d815c820f197c0bf808b0d2a1e9c36a92192159022e641810716f21b1c57e8303016e00e4003874b108a05fc1078cdb011646ea0bcc68b2c55041e0838c8315fa0c1c1cf80b718aa0de40bc8ef1208a128c77c417984a205fa0b8c37929d502de1208bf102f100e601c8c85016e05e40bf820f0e0a31145bc9371258a29d201cc03902fe1e9c34a86d524aa536cb1d816502e1041e1078c44816f02dc642872f020d04661839626820f02dc6428531020e05c401ccc8318aa04ac1bc84bb0071041e8018168816f14c462a853d18da49b40bf84d7132e02dc0c18b96816f05fc0d580b7049a062a05bc5b5201e135c0118639023205145908023020e1d140cc80b71fd5062e4cb93b11f85060e09583ed0a0905fe63f8749041e31140bf8c852142236c0bc937114ea0e2cb3386c90f8105fe1078bcd0ece05bc62a8c7f000e21141b6820f188a265c9b88a75071605fc6368535203e3b1c641417f86da43fc426926b0a0505e6107816882e305c463f8c8117be15a457e81790d3631544fd88ad06f222e478d922b18d905e61bc8fe682e31e9c34a86d50cd64954702416f86f20d620b4d689188905763d38fff0daa503421483b902ca49540ae41658e16366a0aec6d500b504fe20b820f179904f636e942881c303845b6413b8c5e564a099cb75002103fe1e3858a81fb1a644ac40fb8b52289a079c74b115503b6aa6865680973abc53d8ed0801f012c84187ad2596003c317931b082503a62d880e58d9a1f02071cb8307222dc2025d2c90daa488c07286950d2e083c0718017002a00641329127009608f4aac920681c7039438495a30d2e083c36a80e30c5e1eb4927865b07760fc42dc91e50ac61bb2072c0e30c5e1b5432a80e51ce611bc6e040e581c61b5431786550f5a2674b0240e38c5e1b5435e92210e12493c9aa400f8c5e1b5407482512a72003c34b8e732492154c6e0400f81d20944a9c86d50f5a18bc96488c901ca083c25c86510a96155c0079073076a507430c86db0b82537c39d8972801f03a431792c91192083c87180e50daa488c074825127ae18bc96488c90f5a038c8cf9539041e12e4328824d047a155c98d854b01da0cf46e98dc708b2008c0cd80f30e76003a079c7ad0c1e295a076c73b1e5903a65f8862f2086083c07280e78356537a072c6950aa9038eaa892ca81c34adc61b403380664d5206bc7590b8e1324299874b1ab639acab688ef21ee077c067888709020ba4b4a851081a71d247ee88ef123e090443f92a881a3157c6f28133214600941248a10819b1d3c2d693990b8e11947fb40c98996211a063c261000103160408d4e817f1d9ca2740bb8f4e4a2a02ed1a3049e0924808832f0ece045c02e91532bba))) (q (ReplayFast.packedGroup 6 0x67c1c686cb054218fc81682cb108a069408542cb836a0e34365902d04eb3edc422410b871a1b2c0da902d27ca44dc85085ab108a1b2c46c88e3115e216c321862304ea0a3ca08810b19850a3e16590b484eb21143dd8b4902174ffc78140438022090413a86c9051e010c1c6810a80870a3c008824104ea0b6451d8a8707120c0402190a085b3004412086c90b521c3a147c275036a1b2416c8a4d0e9e16a47b9828f21550b660da86c9002209042d8902d21163dcc147d0611b9109d613a8b8d07222dea13ac6cd280229e49bf42018dba1ff20a2d061201e05120aac01b23ca153a0a2c1b729bd006e26b801b2bb502be012823c8037135c914900f20c20f840d2926d0b7216d427f823d015e006c0a291a11fc105162a68200815f05140aa802680371534202801b24da16d436983e11fa601dc30a840105321bc435b401ba4da16d42dc86d307c2135c9149061080a09d403c801b015e02cc4f18d990bce1ce40aa8e4084eb0f8493685b5047a13fc26b92290a9a009c0a2820107c2135c914926d0b6a08f40138145080a13fc2dc879d034a1b4c807854d23423cfc8cb82750d6e41947d98e410856369c18d954484eb3f4c2c28c00847b1b4c31e829b00ed0806216817a83d30cbc3b684d703d2052c11e837306c640cc28041e98f3a43fa03bc6b927e61af203ac07500f201dc4be8ef3127906c66a587310475011e1bb8046819b1b143648c34808f1eac3c780470d36083a023d2ad019a2d8c120828f0f56011c3ed878f041e1a64223902328a64a2c0d880c7166906c60668b6304820a3c3d580470fb61e3c1078699088e408ca298201034a06c413a80c7165506c60638b46819b2d8c120828f0f56011c3ed86dd0f1e083c34c928b204630649568c2b28ae23fc3e38db4808f2d8c02381a5019a1eac3c7820f255a1a6469d40cd819a1eac3c7928b0bda083c34c8d0505be07a2023c1a5051e189412087ab0f1606c416c828f0c4a03341008447255a011c0f5c4c903d50b662f688450d922c7a066c28f0f56111c9459023183a514c06380cc85af22ac4c4428fa55a1eac3c5873d06820a3c16b812b000d0b5e16b87ab0f1e083c34d828f0f161cf422382d91a12283c551800d18cd0b663d5878b0e7a402216bc28f0f56111c94581a519d50a3e16b87ab2516111c3c7820f0d36348c34c8d1d0d862d8c1208b3704021e2c39c85ad07ba416c32388c7116a21b49568d170a5e36d44618bb30db6112c14742d784021eac3c784470992083c5b1869b0d32090416b8d41295a0a4a16bc44705ae1eac3c7820f0d32080413a92ad1a710b5e1008b6304821324361829387ba51ec11d427598b221e445285a70a66171c50385fc84031eac3c5873d213507e62998f5283d314cc2d387ab06ee1e2c39e834102123d720dbc1b52d59068e57a87030606519a0aec38502b90686128833e830b0aac345962c81e30c1c1808bc680cf512456d405186f2454a006c3870b56171c3ac85ed0de60b5c36284a505b21b7c3708051036e15ecadf88e911de0e6c2ff8533073a0e444418849102621b410091e1034203c425d800d030a068c13a851723f6131c269844b08a2166c43187eb13b626e450491e912c900362e385ab0d8a12942f68759070e0b6436f86e100a206dc1cd85ff073a23a442488ef10da08048f086f31026068407895bf110614cc298857b033e00348fd84790376112c1e58065076e0424b4a851703d2114426391c310c614142cd89db0fd500362e385ab0d8a12942f6838705b21b7c3708051036e0e6c2ff839d11d22124477886d04024784379853910260684078819f00fe0204033800d03d2470c7d38d8883d33e9c6c040f1870e067c0f4808103463ae48e18e7d001b1fa43e18837001a03c4149838083d311e47148065267236920d0c50b24e63ea40d084970bd106861c381f703f2068473380532d2a1f0c0dd800d01e2020484841a1833e06840d182751c7246246e740518d8a129416c86e10dbe17b428586f300a249cc0f48201092e17a40fb81f90736356413a8d5683d3142c2f680510de649cc25281e91abd014636284a505b21b7c2f685c70de635c40288d6109165672028c5ed03fe122c25d8417098249c406f80d91ad635246aa805125f21f3c8bd42d98b8e1d6446242d78b56171c37a42d5a57a141a169c74d0ede23d2165c3890d9620e4b40957c85931d2487e42c78b3a52f215dc5ad299d0abe36488af0b5a0f7449790ae85530c1c10242a780ae4d82152c24905a50a561288b9480bb0db402e42879ec2428446c909f26e2299a0edc02525b107365ba8e2719ba04c419c835680b75034214805a839707340e540cd819a2d640ed8b4b0556401c5aa8b39050e2d4431281a5165a0a4629982f0850f03345ac9459041d07360668b59201a07320d9d01d067d03360e680cd2142236443c82871672076c5a595c30212316461740cd850e2ce45778291019a083c1628b512482076c5a5853b0e9e06cc3b94291872a2c52066c0cd033e2cb40ed8b4b050e2ce42e3839f0bf503361438b39165a076c4228b4b0a7606d45a881ab04a24dbc06690a8850f076c5a58287162a0a4451f85ab034a577476a82c516a206ac128936f1536544a148c1cb050e2c541079499165a076c76a8931065e1db4ae18d110212046c1878b4309be) (q (ReplayFast.packedGroup 6 0x2ac0c8808500d60b2ca6a84570da616dcb34866902422c0c152829b1ea23ed416082d0859702142db806b00e601b403885911c020a6c27381210cd1059e4da8391131500be042818f0da616dc7f782c32cd201ac0178017061a1cfc3a185910d6e059c414806d00e60b2c4848781179a3d846e285331c3d0c3603580850b6e59a401780190da6063c09082cf061a37c435b829908aa19a2186c6d30c6a1aec2db8fef00e601b435a8e230f063842167c6d300e601b40388167059e38043588a42859f1b4c22a86b31f6a0b3a017c6d30322063c0f3830b004e0a9414d8f512aa6059c017430b8da606440f3818f004a25748a242c389b2521a160c7632041021604286d72bae1e9c8d7884505fe08c443b82c31376263c4ee83830e9623a43648a0324860b0492c42c38f4e0b0c4bf89b10736132c7ac895a85870e441ca898712ae40543b38ffb13050216185808505fe16dc18682f3094a01bc0388e9505864b4475487831d750c36437914722590ba64bf937102070e6c4ad408585d21e6c3d38103061a063c0c88085010e079c35b86bd0536395c581430d85d21e9c185c07300da0bfc118886523f60bca118c23113760afe1c8898e8463223c03780732429040e08182e921ca1e9c3cd81c1038a021c30a94d10b222c0c22a81e704623f6489987670efe1df4809817c847b0e444cc4103878201ac17490e50f4e1e6c04381032bb208f458190f508b108f6042823d1ea2063c22a81671f69040e0e081c7010e0a6c15f86b5004e3e4408187450ef61d9c3b1877f1efe585c87142ff93820bf61c8802a85e7271c178c39113410ba60e38fee825b57cc063812d0ade048c8f986c1033e01bc038859905d20bc417f950105fa0bcc3568e971d2610746c242fd8b760bf40e08fff2be20efc00c91a685ff048c95842fd8b761ea40e095f10c42338a178c2f107dd04b609191f30ad64d5c09191f30b7604b410c81d685f7024c004806d00e235e470187ef1bfd04b62b5819f0126002403780712a0204b40e082f30d5a38fc74b8e930fde3612096c56b0b7657c403583bf2ac200641bc812c85e7024c004806f00e63ad46c38e430fde3ac2178c7a90c9a194c1bc966b0f110ba603680711356250457a89cf07120c049188f6485c701bc03684311bc50b864bf82cd872a255a063c0c70f220b3448d82e112aa24cc17186cf0da228ac2f28a1e85c70b844aa80c70d9a0b3448d85b1071a01bc03991d7152e16e450589ed23aa1d2c7d042e1818e434c36989ed05c2213c4d282cd1236031c3d8806f00da01c41c38381065a25ec54b83692346570c60383ad210a0af46eb42e1818e1ec40378073112e47549598a0a859b031c171920084eb0e6c4d240c7850e2694039806f04ea031c1438a0b034a27b48ea889310f60e6c4bd95c32bba042462c89fc818f284c1bb82ab201a514c49383f9018e25a213ac28704e90b2e039806d1c450a1e805804684eb09d448d85b7142601cc036820f0b52433c51591fb10da0a1c50f924113da1d2c165895502ba2692165c2e9041d0a1e509807300da09d448d85b7219e28ac8fd886d119e21a443d84a50b5224cc035852f12aa06944f683dd21d6267c16689fc84eb284c13a8955050e083c1708a2b0596287c174d56905c70da44d2839b12f50b2e039806d23f621ac2d5874905950b8613a8955050e16ac039806d1e0a094c4f68a1f012e0f7410f886b0597234c1c389a4850f083c36286c9145638f450f42758d9a0e342d5806f00da01c40d289ed0e961e6440a88410376447c15c4175a09e04be0ab9010821f4afc8be40af8c7e1dc40da8175021616f4364810f257a02bc6bf83cb0f0e09d42d4854509421de446c88e110ce22a423c812f0c0109d6162810f021606d495e80af1afe1b241e58a29005609d4661838f185909d63b882c5021e042c0da85bd04ea3fba087c6c9011e0b140da810b02ea043c5c58b6717321d541eb87751452237c5e287c705e62f1c51086ff060e019a087c10b02ea1d3c0da863f021e16a436485bd07ae1514250877511b2238443388a908f2541c097c07d03f65202057c4dd09b2136c057812f004d09d617987b282eb05d414382cb058a09d4a6e4287850e06d2165c2c5024a05d40da808f170e26dc9c38caf1ee6327a0bac1b502ea0a1e14382dd03690a1e95e938684eb1d4c7b64175908a248c16283831ec23dcc0154125836a403c085c2c502160a1c003410b858a3dcc5e6408f811e0694085408f811e4184085408f859609d408582a10c7e0b84a0b84d90b7a04c43f282dd2ba6098c6df9155201e05d40928de7011e3ea42cb42e1859609d408586cb05c20e149bf42e18e9e1b2c150863f02620b745798351021e090c29888dc85bb04c42b3835085970e443a786cb071242ac2d4802a84eb0a8431f804282170b2c16295bd2b8609040848275108a042c365874f21424dfc7ce88d9070a1cc443c922509e24dc45374275854218fc13a82cb05b70cbcade83692bce40ba165c2cb071218fc1c2874f148d09d642286cb0c7e09d416d8d53163a40b216dc2c50ee20e2464b88450d960a8431f810f07ae4b0c5b942d98d964dfa13ac405058a09d4165c74f108a1b2c85542758d9618fc1c4827527ca090c6db427599863dcc653410b833e06d4365810b071a090413a937e8217) (ReplayFast.packedGroup 6 0x24e41e8857216900160178301071601b403882b1107e204c8ef8099001200141bc839500da25a44bb800f008a024c4b74005860200241bc8085018e1bcc190800500da381c9eb8ef0813302140048005018e01bc3b380990de60c14190836d065e3a7c8e18360813302641208b9500110266017838b0012001403680710132072c18082b1107e204c7c58918813300243b3802f071601b4038836d065e58ec9ef83f901321b2c31294850c850266036807112520c04158883b105a028a049c3f90c4a36e2042c093010a031c17f40858012031c04c8085052a00e2042c099005e02141c880090f523fbc2dc8986810b02142d2838b001e031c03780730e964754447944d05e5021604282be813300bc04280991406031c04289bb071600243d48fef0b7203544ee409980121ea40178103013a08f41c585a500de01cc03687490d92035404c88e911de2054447886d037215f423a84771fde07ec2e0849d07ae16e430f89ce813b031c037807300da270c06c86c923aa0f7404e88948207169400487a9018e01bc039806d0b0222544358fef0b72040c4e191ed1361040e1c883951f16255a06cc0090f52031c4d889b50b720552049c02f018e024c1c3838b12fd024e2d580850012031c037807300da024c4dd9215113220540dd810928ba00e2049c0c7010a477c118880a810b024c06380d9138e0214002890b23c21b14432886b109225fc2d5806f00e20e1c1c0872b11a5036606380050126242c36980090f4e35dc4d8897f070e0354a7789c281ab01cc03686c907ba3d9404ec86b043d024e042802f071616ac8ef8815072202644cc80090722024ca7789a081331d248e24093810a00bc8ef881110d64782042c6d30012031c04980851381024e3698009072200ac042c7a9256500be00280c7120e0e444854009934a031c1c889c8800b0014004937112f5002613a8005818e04b4017836d005e0014037807300da38440048ea6805f00bc01c4005800a00e4002802f87220b82005c39112750016005800521ca1d9c035806f00da517408d836d065e2e546ec90bf1f46406a005c00521ca01bc038802f001600e6081897e805f00148728391059a01bc038800b86e63a42004c1c528b900160048005038a00e4a2e800a800b001401c802f001500e61ca90d08017256c1c88956800b002400286b31f3e1ab435a800b012600e417f809903820c94042809d013657a42ac82f311423b2c7ba85f91edd0276aab8efc810b1ab40e387a10f021e0c0424099800a1acc35686b50016024c01c806d1c6a38a417986f70642382a01cc7a700724b4c38e829f0d36009458c409380161ab400286b3012602743d3803901321c7c2188efc813b01b471984310975026e3b19388813312240ed954280171e8c0054085aa023a8a005c6b50d5a0014359800905fe002c0e381c1012602143d0832501360264179400b8012002c17f86b300da027471585ef0aba38c204ec00900da0bfc35686b3013a03546f7409d8d6601b42f88e3100da0362005c06d05fe1acc005809d1bde17c471880d99c6e1e1470d409d8d5a0bfc005809d01ab070c837892d1cf50276359806d1c5617bc2f98e311bde070c3d087811c6d002e00282ff0d6a1ab435981c70382024c04287a1064a002c04c809b8be617c47b587811ee1026676c8ecb0bde1e0476f400b8b8e27e2004c0090d660024002806f00da1ab435a800b1bc23afc0498eb9010a0c9475286f705e5024e35a886f01320efc3d3968520a5002e00486ad000a002c04982eb27a5024e049809b0b0e21ba04dc06f00da378a049c06f00da024c04c8dd10136377c2f882fe813701bc03687851bb10266244886f01b21a6c25e4093800a024c01c869b1df9024e244886f05c64e72005c0090d6a1ab4002806f00da002c6ee82ff010a0bcc1928ea11d76024c74580d50392538493e8e450f0214247598eb709da199c18289b0812701bc2f88eb70f0a3aa2042c7a70e464b4c864400b80121ad4356800500160bfc037806d0be61294179872325a643247fe8dd080171e9c17f84a505e5002603780711d320024038806f0f463a72004c06f00e23a6497780090f4e21bc74a82ff0bde3a5c3c08e9a80131254977806f00e21aaca708e8705fe17cc2f88e951d2e03642b884bc800b01cc0e9806d010a001411f8e24800b07dc002808503a60484004850b00e601b4274819d1b9a01c4700800b22265234358840f20f21574aea400b81260274039806d0cbe1a0c1728df880130214036807303a613a4002819d1b9a048471081670a1a387c004857124c1002603680730016002404c809b0cbe1a0c6fc834d235609aa11fc1210f4638820fbc08503a6048424c807300da38843d18e2483a7001430a4121800a021409081f70c2a13a2090c005214d00be036807106e637f2002c5b72cd2021417482fd000a074c17884e900de01b425284552b3a3772002c073054a0214036823f1bd646dc0178121000908fe2db966903f60214152823f005d0a968728004847f16dc0eb807300da01ac0388e01053639fc00c863b08124512090c58f00da01cc03880851c020a642db84070cd1001601784df0eca06440c782c30b6e59a4042819f00d601b4a7c845702423824167823f05322634abf90212d1e00142ae82fa805f00bc7d48121815a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a401e80292cfe447484780930146067c02a40a39e8a396c7aa84ed1c32028c0ac8e772b5e1fdc82592fd1d5e07bc07784611e95028e7a28e5b1eaa13b470c8ed1047207842f891c108c20e9400882a11e9618542458fed1b7e4b8a049c0531eae01a401e8e5b2cfe00648478e1902c205cc73b87bd1da2028c049840c81470304285855714c617cc8ad8f4e80ab00140298f5700d200f472d967f1e8a447477d80290032004c84780a3081e10340b1850b0002015411380c71eaa05840b98e770f7a3b44075958722ba1fdc82583d30221031e77d8e190cbe00041238f311eae14c40638ed102fa07842f88149238244149e540c7842a05641778e7480a701a401e911d002a423c06394eb00a5031e72d8e19033e08e40d381f3032a3aba029c00500d200f472d967f1e8a447477d80290032004c00b8497081a14ac28e94fb19a239dc7aa944102c6014c07584ed22962a840008a910fda089c1e887b4814759fc847809389160e92045cd39168e09846154085a01a3182039d2c902560f9c8d487b680e312943628b9f0796258417392a680df1d2c8b7406d871a017a035c3a7199d00be88e82a28017001427784cf099a417a004c74f03fe172c4534005800a23640174005801600140368705010a01ac038812b0482021444888af00120e7c002877100de01cc0a286c91316191c2c083cb1b7e263a038c00500e20d143a1832f2ae202ba038c00502620042036c071010a20e4004806d00d624ec49a8920810b08f4004407190720024002806d00e206ac120806b1276549c490406b87220022005c00500121d1c035808b0b5a024c00581ab12960e2436688aa801720e4120808500160022049c009000a1c1411e408b907200144f281ab048202143828942810b0024036807107125a1a035c867012600241c8898680730f2c16a4009801200be85080048013002400288d9115e20e4017803900d61ebc04280a3058a0da404595bc814720344cc839b12de570c08483690f5e01bc03686cf219e374c6bb92d10b3a2834aee89e5122606ec1a589f2812701cc03686c924a1021646c8891000a030c002806f00e6433c0498999131e0b1490a8d1106d2570c042802a8127001409f82c5073625ba045c08b2b85021603780710b76301c41393351d2101ae0028a1b058a56f412089a100da01c4035824904e6254c1c282b880d7001450d82c52b7a344412b86c9014500e646c88db010a00e44d08005041e344438295bd2b8609340354039800a236446d8085107201b4038820f1a221c14ade95c304820934035803912a501ae03587af23ea1a5c07b8e831d3502160028705112220e4002874700de01cc04289a112761ebc36a800f005648544c792d101d2241a042c00503560904042839b126d0216036807100730e14b43402f801200e400282c5005e25bc1cd8998805f00143828005058a00bc9b48085128e01cc03788d9112247544a1886723c225444a4408591b2219c049402f800a0b1446c8867107201cc03680710d8e0214120802f057224a41c68903226a47ec49340858186001201cc00911b222bc01c86c3010a028e035806f00e601b46888369065e56f4ae1824904823d6c32183f90c461dac3a280991d4e38440e2815e81331daca6c8e61004d021631f806f00da01c468883692b7a570c99a8dfd1d223d7c0e2903a80732364448886710720014035806f00e600e41b487052b7a09040429369203a25142c0894701272a5c8f08948810b01b403886c7005e0ae41c28920807320e403680712b7a24a412094fd2b860424ade832f06d23444035894b26d2092401c95c11caa18ec0a64039912221e403780730b02280c54b8a0d18b206944f2402f80da01c4a784009800a01b40388009138e00bc49f86c7124a0c0c85088d910720ad41208243010900be0028009138e00bc485897f0e0a270c3619382805f25fc00280390012271c035806f00e601c4197870513861d3c85086c311b2212c448802f07021e5c04982410492093c9f28f9d07f2188c398876b0afe3c9c4dd4093800a00e485088d910f222bc38289c3065e0d148f88109036226c2017c009138e00e400287051386428446c86c30e9e0cbc399837d1f3a0b2412085ad23e226c2004c02f0f5a002448585bb23dd02160d589c2805f001401789c3015e00249b8890a805f0024485800500d618bc0d58705023a093412a8a6b23ea098c25b4009800a00244e0800f13861b249c1897e80130014017893f001226c42a080050e0a2a644e14009833e0022017c005033e0044120874700e219da004c0050e0a41840da89c2800b031c0028039005e031c0428005127e0e34004806f00da3e2c1b989c10b56024c0dc81bb03f6042413289b5124a25fc00689c7008a22141fc805f1385024e405888f101e21ec063800500123e2c4e0806f00e648544dd8093000a031c004872f13621d2c408883d102600bc7c589c10b560dcc042893f071a01b403889f112fe09040ae82b9138e1b2c44289c281270424063800500123e2c4e0806b0e5e0cbc0938117136244fc62c8a2513690016042800b000a02641ca891c800b00bc1c5806f00da01c4180800501260adc3c981b91026216485a4005800a090404c802f0012080c05180d5071e00aa06ac009000a090404e40a392d202763d4856f02c9) (q (ReplayFast.packedGroup 6 0x33ac42285410e0a2ecc3bc88db18e20e1407240cf837a033c7b98cea819f17b4065d061015d0226018805d19561c14020cca501120104654805d1956428446c8a812786511c61f4089a6e23d8202ec03100ba3d82018c031170a033c6538f61008232a41909469009b0db400186931e6100c608a8ca5008232a45c286c7019e329c7b08349135e32ac85088d911be235c457882f0f8e220458494691196090c96f86ff0e9e1b8436f86db1f3a42ec14586230e62189c3148259019600c413596431046209464f8089009a173c09b8516822b3d8406780ed194d033e0208ca90dba3d840678cab0ece010408a8ca50cbe1b44317826d0255033e85088df0f8e010465480cf170a232c58440cf819e04560208ca91ec2045465581391e66288a09ccf610ece0964095c36d2b99045631290a111be22f497b409babda026a059c56d041101060a48cab016601044228b731d7a4dfa059c149195602cc12081148167010400380b30b8e327c2e28ca10b82052465589b300221c9c2db90f3080e0c4a059cf612bba02ca08ac143019f1c1465240b3829232ac0958ca7260e30fc1ce839b0082001c3ab8845135e327c13484c51fee033c059906b19564f6c46b8881241e045426a8138829304ac6538b09033205220a1cf610286066465541438256329c3128751262501060a68cab02861eb40aa824100823fba0aac14d1956428446c88af001e32940958ca70c4a1b24321414d8256329c5848f8b0293028c5f541439612050c00194dc8287003c0a18cab170a32940958ca7291a1a6c9ee856b09662fac11182a72291050e6528b850d9604ac6539077161104ae095800f194a1abc655812f8a1e1b3c0019223036904ae357812b194a50fc120940d079632ac3828b850c5a1b543a3803f03062a02095ccab015e04bc09591a2825f02bc00186910dce176c197876b011e2e1400389b3049e4bc431a840508963c9c64f8245194104ae655836b015d04563a9851481db000c1b5803481c70cbc06a80d880cb15140034005800a019206bc00501ad02d6002889e816700149d54089800a1ee202ac00510b90136002907a806b00d4346862d0ed60ffc341833725923e8c9aa40358d1a18b43b586870bb609c41ff862d0d1a1a1c36892c9244203b401a84e70c2900be1978255049a19249648e5480070dac197833f000601248084003809a000c17a8055005e1a8c942864f0c921ae2017c76b065e01340178003045a022433687451f063c9c19795dd00aa00bc1078341021202d41c880b2816b327464a94bb061e3242059cc5d18a6313c29b830e8113083c044404d86ce0cbc00180550166578402640b3a02200bc10780b300aa4dc405a819303561c0404780e2816b00bc10780b314fe04241e48055000604ac2b981e3199a21147a1875920fa3854236928f1cd64b8a059c05500060cbc8fc95e10d450156197876706be01548d1800305ea47e410780b30f361e9c95285830d4102ce3b3832f06c21d9c097878a80ab01543b3832f19b20d7a02ac02f041e0154044c985135901560ac820f2c760c8401781a3065e0cfc0018767005e0cbc12a824d0c923c9c7c585e10e2e3cba001c32f06d60cfc1b5832f0682045c024906100061dac01780890e06015405f937115ea083c7aa80b30492094483180b51e620c1c4d68c9d0c6e3954a5d40b585da42149cb83a48007022402a80bf26e20dac0178af5065e083caee80030166093c128834120c2045408b80b1227e1b4c536919f29ea08a462f40b38642068c79840898112577402a80bf06d6083c8308f55199a1eb40904089a0da092486092f080ab01541b5817480ab01541b5832f06820dac0ab835c80ab00bc3b5873926e20dac197820f24fe4a1493a80ab016a0d04238823515ea1c0c798897d060e30f2026c6a3001e1a92017c02f07724d148278055005e0ee49a2832f0296050caf1804d06850156017805507724d14197836b02964c54a58405587724d14827402f80aa0f1400c832f003e00941e08e5500460f0c79e8413015a00bcb0c91ad0ece0dac9b88da10d4606840448e1280ab0dac9a280b322c601548d340b3a68a02cc01780ad081e103402ac32f247e01541af40b3865e36840a6814902aa0cbc3518411081e02cc0d94155a68a0cbc3d393df204a10442918360829b36840a681550d42104420780b302b340745ca41559b420cbc0a4c1491fc505366d0832f0d4a1a9c89481498cf253a20a2d63f037904fe054909922ea3c62096c12714220924aef4127849e49a2090c4132c32498485680b9015a4fe2088c16f0256271200ac0150059040e386879b2bdd03e618f8cbe8097098402540f79a5e40c469340efa8ca51545c440eb8336349a06ec571008d036612e8f8281ab0924137829b2545031e1bc82d281831d8c7fd40bd8d364fa2051c26101270de404f405386ea027a025c30321724ae2014c3770556027a001d08f1c3200a405380a9015a02f406f80dd01b63d3c798806300a605b40a9800305420ab47798efb045e4cd454994fe80073b4473b8f550bf23864001819f009603bc22f8f4a800707748e090cd000600dc40d8f4520d65b0414b40538052036c76880dd1e6202ac8478e191cb6014c11c91cb0fba207407c40558a4e5b12029cf311c320a841568ef3249a3bea014c0531eae) (ReplayFast.packedGroup 6 0x2cfc55a8085184602fc0518d2e817f0aac04a4085967e40340cc8cbb1a620c1c042865f02ca03dc2988610810b066469886c5167e403465d83071a5e1cbc36e808525821bea052c02d005202fc06981b3156606ec806836d0ece2e54397824101f20cbc3a481c3014a4b3c65e41bb83662acc06980bf005206ec0e181b90381070e3618749167a2d042528e8c838302fc06981b303762acc01489d7117200b405d80dd17de45e465e41bb837600b20d9c02d0f5206cc2dc8fee836700b405d856b0f52409402380bf005206e47b08991197903e669a899119ed034e01680bb0d36034c1bc8fc681a700b4b3481110b7d02fe01686af005a02ec8188ab3005a02ec81886930e9200a436488ab118e034c07c8a3903962cf430b8531017e068a07cc0bb005a1d2481880290d9222ac46380d30d2603e46d7949081f302ec01680d3055200b405d8693072a36bc61340d3a0620aac4de8cb9197e36d436d96410c6a160c04d402d80a200b40148d3301f233040d98ac10d92069406941b3805a0704a2d81b2838300b402886c91a6506ce01680f919820bdc01680f91982014469980290366434c069cc7d19f20f741cd80d306d230a20d9c02d00a234cc5a28bc104861d245ff8aba81f300b41c88c7c817700b40d9815500a200a4088837901f214c40e085350a7e070c05d8d0f0c0e349a0e1cb310c0e2cf205dc3790006070c02280bb019e024c1308c14838705541ec837905a6211469586c301a507061bc8111041e000c0aa805100522c9c67980410e9207043b1804511ea33dc42280070d8612ac9be40f986f20444107800302aa014407c8cf300822a740e087490ec6011447a8cf71e8e001a0e0cb271812028c67a40f9841e000c07c8a85072a298207cc5af02aa03e401486c90c8103e6107800300a203be6118095872a32ea03dc0ef01f101460288b9d00a24a6c36c802d00f602540738d36812b0254001807b00a2016c0bc81bb839634d40518c26812b0144ab4837900f601440168e3d1a6d01ee0e0807b02aa000c10786c51ec200a4028874b09460f5415d897505f201f4929407b8d8a01ec0288251005a33e40e186990436017203dc0511a5255a40e0802d00521d2c45588c7012a1a645a281bd0dba1bec183807a812b09449aa4051805a00a404a81bb00a22f0455d8b451a6e01cc1818fdb19f21d2c8da81bd0d1a2ffc120935480a306ec04a80dd00a246f40c94051837619ac0e08029038a2e24586805d0e9646d40288cbc838b06ec1c88395237a2f720e1c085276d07062d685b1153906ee10781c1037652da0e0c20f000602540c98095041e0c840aa802901de06ec5c491dd150a020425191151ad24d3c6a741bb800606e61ca90d4812b00b402d80950367000c107941a812b00b402d8073001e16fc36a8c7d072247f4660402d812a1d3c0088241005a06e40d99589275e4fd41818775244e236441c8468837300b4008824103662acc00793a527ca36cc0dd41b3805a00a49bf41958796060a016c095005200b409dc7930e9e531c3668bbe805b02546e186f3032a02546e1801104aa253412691f5005a02546e1894d027502560d986c900524dfc2ce80951b8e06e20ddc5b1156d06e60dc802926fe000c04a8011049e0924369917d176e41020d9c705005206ec3828c77036606e638281b883774e949bf40958e0a02540dcc1b518460e6c63b40958e0a1d1c85088d9012a31dc55a93732b7e06ce1c881891975025601490610129065610780030326003c0ca81a7961a068e1ca8ae8832b1c1485088e310b606545308bef16ca4f446104195872a428446d870503462a120c9ccbf072a309a09dc1ab048218bc382800f249207d409d83cb041a0a345598747005242849bf88db26124e640c98edb032a068c3668a4a8347068c1ca8b8883471d1c074419594c219dc5b24193955219dc5d6407b86ea3302014c8f9032a0e1c57d8c4300f631f480680290556523c5ee407b832a0e1c03d8c7711f2310c0c981b503431b4c0ba4195832623e403d87970f2a243c5428ab5032a2aec3a781b5065e570cade8d11021209041248f9d27ca188c55b8ef50ed62aa43a287c901b22a720caca39201a00a41558a6104c22ada03dc8f903261c141288195070e2a1403d8aba832b310c03d8c7c8327064c525838716ed064e1c2838d14e504d656c8261026906263608175821e56f412483692b8634444138175031209b41ae865901ea0c443b44189a63244fa0bad5c31a2256f431a876b013242c435e8151249e39920b9c349036a0d24b56416f84c2014a0b3c7490e962d4c597807300050596a49800282c757b4b1f415f9d92341a0aec39b20c22fe20acc16d02e6423c6f44157848648120aac00304210486465851b056502f60018c490179039e073812080cb150c032414d8b763fba0a4c0410a6632da0a1c5a5115504e63628c88826f29ac25b4121849609448ff86570c6253fa05ed1950c5e1b5486f405b80b61a5435f405b83321e9c34a913b00b602f4090412b831254e202dc05b1ffd039e12886970006094c34a80e681cb08ac39240cf819e32cc1c88c70819f0a1c0de80cf1a2e1ec40728d1d058a0da4ade95c3022b27dc85240e5819e345c0078d23037a1d1c38281ab166e2ecc120913525222aba067c1a5019e34740de85ed0e8e))) (q (ReplayFast.packedGroup 6 0x2bc5c38083989629b2020c003008101962cf8f93283e17f202ccdbd224618dc52c405786de196202ac6d10c5e0152020c07b0e0a01040cb81e4808301ec0d5804104aa4b24126877101461a92020c06500f606ac12086d10c5e4b24382820f0ee21d1c0aa9195017a536c1e58fa30e9e1dd446f88e3105e216c052804100ae2e440c18a8d04c6020a02bc255049a4654368820f064204a41208155016a0c0485a828b050a07ec02b8259274e1ecc25d87a11e6e16f427d841f0122016205ac39516d501060aa807b041e019405e919507964b240d586d129b63e8c052870504aa09343a78775064204a4120804103160c1c9d384bb14423cda020c8df0f8e2364433919507961b44a6d862f02aa477405a8d8f1f36175c2ec85a3171e2e2c36d801900821754aaa40b58606589a052c70503561d3c3ba88df0f8e236443388db04821b44317874703962a6c05280b515a203a46c78a350b46098c00c40b583961d3c120818b071e2b3a052cae703162b32051c6d106460fd2032c07b0da218bc382820f02aa428446c88df10ce1f1c0328031014647742d683d51d02363c9bd40a382aa083c03d870500ca00c42a1811d032e003c9e180a30a86428447088a911be22f446c887911b61d1c1ea84ef0e6202d40748ad1171e02945c540b5a142238445488df117a28d45458a87014b198c3d18f3881472d7477b876080cb01ec85088e11152083c3828155014604740078065108a0e5477b937f0d9a29049048b668147028c03d8705041e05540528395062d029685088df0f8e04640528389072a082c60840a597524dec74040a3a142237c3e388d910ce01ec38281ab0e9e0904368862f02aa028c0e58a9b0316435c56a40a380f61c141078155023a003c7dc934d00ca544c3668085872a2b3203dc05d015e06d4112815500ba083c8af8f6080db017405781b500da3bb40aa805d041e457c044406d82aa0174107801900da02242a19211020101b602e81b50262017405781b50b76158c50e405d841e5ab2024c7af06321b5c86c8047a5a20062020c6d104fa058a00cc019014a01b486e4019841e029400c80410ab2011c03d804902ca32f2024c019008252340528559008e32fc0248cbb00f62c3436189b90a161b7447e81e903da01741ee8ad3220622bc23f84a9094a231c48080b480f700640208559008e029486e4049803203f4020c019008240c4052856b008e32f43d49025161a028c5f74041814a00642f08041195a32e42e3811106f215c40fc805c8083037400c403786f20d52014c1310aca08dc26e94a28033012400c82a10052010404280368033006405d804900f61c1463b401987220064036839b17dd02ee0248041005202145dd4049808201ec03686cf0052488c057404180f601b405d8ae90eaa0064586804900821c140d58ad90482062a05dc07b009201040368019014a2fbc95c88d911be20e43e3870503562e241208121070a310a052c06d03710126036801903250106036801903260064020806d21ba0c1c0d1404180f601b401b874f0d86469436d8041027a06e43698019197a18548e4404180f602bc3a7877511b222bc00c8029009251fc5868b892466529c1e583dd02aa010404ac1311cd1012603d874f0eea23641ca8b6515d20e24121846a806f01b461180950033006403d806d0589006603d8029006e0124964862f003206ac01280a501762bec5bb83e92b1e095412695c30dba026463c40bb814a00a401b9135009201ec85080bb11be2d945748c21017f1f1c29740bb814a083c0148037226a012403d90a111be1f1c05d924117422c9c2978006817702ec052803700f600a489a8049017e03045dc82830db613d2060c03700f6083c05d80bf2142237c3e380a5009203042978bbc81831b444d183cb0bad02fe01b807b041e00a489a839f033e2cf45a08c03080a2cc205dc07b2142237c3e380a5006e00a489a86dd017636d459e40bb806e1b4403d81ab0c5e197c8cf80a50dba01243a793930269029601480370092009400c8c7a804b1ebc0834019841e00dc03d81ab0052012485088df0f8e236489a86d12592020c0128023003205fc8fa9241108a02941c28bb9177e4d4c5de40a58e8e04ec45540838c5e1b4403b8a6b249a05a41f4405580ee03fc14e924c80931c1403d403780522a5463b8029006e552c69840379a4e01ec3a78b3f0eea235c7c787a511be1f1c46c886700920a845008029033e1b4ca0a86c5094a36d410294270db61b841848d2f2392112c23a88c3006e020c1e587d705aa015467985cb0a823fd2024cb3f00f61d1c5dd8385014a34c4024830301d50296aa58028810b18bc09b811c80f700a463e839b26e230a2036d3710051014636d86dd02890136251815480931b0c3638bba805b0f640aa4029817600b406e802d022200a4042804d009200b405d806d206201440528845017e1d241ca8b8928fe030403d8bfe817f2ba45b28bef18420c049fb82030745029605f8c2280db012402880ef014a013404280d301ee32f47e7806d171103de06980a500920134042839516ca309452e806c81a701240d340a5822200b2024c085005a01440888767172a517402495dd1da6095a026c085005a014451c8ab5150a292c180839514c206641908ab91b76013455b4085805a02ec0288029014a) (q (ReplayFast.packedGroup 6 0x4dc436487712142236445788db002e1d1c00882410c863d6c311824f04920164724909f1156006403085b122e608a448686ee80b3005c0d08a66803b080c91d4017802e00743d782c50c7e56f4ae18369222d0076047806f002e0b1485088d9115e0d2431f8771008256f468883690482579c12b93352496000400e823301ca3c8434f876b034a029436d80592c863c7c9568176814b3c843388f22811f01bc00b82c52b8604249b88a53034a2ea42d795dd0f922ed2038c593003101be04792ad002f01bc038808f0bda005a038c071014a428484f88d8814b01bc0528017171502961c880a480cf2f1c0788066814b01bc038863f16fe4a545b78acf1cf21d3c850922726fe238c42d92d70bee005c015406f8c7e01bc05285ed008502c62de8e7123e204c4895406fa6e2147c0574017814a005c9b880a4802f18fc03d87710b7615b410c8123040e0c840eb81d12a0205ec0ce806f080a005c982869f04ee2e6a052c0b50d921d1c03890a111b6236445780a5002209040588646814b02940608a45278602ea060c0a5036a0cbc85088d900e203041578a488183428446c80c104860c0423540c1a1422364519929917f902960da90a111c6216c46c80a501820a3c94c827881832a9485088d900e21d1c93140a5865e428405288d8817701c416c40b5836a428446c8771016a023c52690a111b201c43a380bb00321b240a140bba88a0102058c3cb07ae55ec0aa9367003101c6058807121420cbc46c9371055e372205ac32f055e0182038c07116b502c6065874f0082157c02087950eea236445781cd19a501c631f83490eaa01ec16280af036a02d42dd8dc70eea2364457807105ba09cc323834907ba3d82038c75506920b140da80af0b7618fc6e3877511b222bc03d80b5016201c405d40bd83220c2c01340bb9ec202de3648f68816b1d541a482c5036a1dd446c8879115e09045ba8f61066a2b4c5be8dc480e3157c03840b387c618bc96486d1049a3e8c13180ff00ed02860959354812b1c1456f406f8ba6471c1df8618801300240a5836b06ce000c9b8855b0022013c0c04009abba0022005c5410bf900260378009044206da004c06f001201ec00d81a50085002603781b52b9e07ec037807b0ab6025404d821d06ea00240da800b0736319203fcb2b013e0984681400b8eaa15043b988e11152556c00893c71c2a117c2338f491e860eecb474009836a211403d93ef12da30345328c2b15da1d3c45387730012172446c88e110f222a4aad84051866027c12d825f00224f1c70a807f094e119c005409b836a05cc5f94095836a0e7c0b98bf480df085c9b88219024a5ab2036c53502a90036645800d2bba01b2006d38b198e025461b95c306d20034ad6801919164dc45638c07030e3ab495685e0801b026c0068095186d00369c58cc72b860da4ade80a1001a1ec408a400da716331cae195bd06d23484037800d158d02869c58cc72b7a0da4197806f158e028454b95e10da6579a050d38b198e56f41b495c31a4200366458d3d001a02846a2409b812a577461b40958736322a049c349016e06f2037c06f19150246aec8299230901c60988cdd15ca528c1a88ee729063e32037d37100db0e6c61b402980e200a45388c4100da00dcaf98caf012232c465a80290f2a26dc0378db5118e22bc05d839b04822e545f6406f8db61b7403780ce812300a4538806d006e09440b8406da9ee00a601b8029196a01b40148cb5006e024435780ce81232c2c130865f0692024c01b4071817a00da036c19917d900a6379806d196200dc0388caf018e2c2c01b87a90e9240c42b580cf204a36ec36e899117da2e1c8bb8089117600a44ea8a8280e312942d4806d19621b0c3798749006e26dc746819b254e033c8f186db00df18d42c186d32c7e026c337406d80da231c01b805b196a01bc541809104a24f5c0388b870642478c06240918da257bc9aa80cf0d323e6c0aa4071806e016c65a8b0b048209449488b8680df00dc02d8cb516161b1436891f3035a32bc0448845094a1d2c0378071108209041288b8723c60acc28d86fc80db00dc02d8cb50d8a1b440368a8323e606b4044884501e501b601b805b196a1b147288111011100de65b90a111b60104585806d170e00dc658874701d21b345419241011216b405992172a260e146204037806e1cd2036d0a111b201b465a8705196202d4585406d915e1c1465886c3012a0904008806d012102d605e80b5196d02f60cc94d717d902d63648037170e1b5c457809504820044036922326e2042a01bc8af04864d9401b80ce814749040204095806e4f94067406d8c7e26dc05d813106aa0b54120834529060cbc0368379196d024643c88af011206c40848345065e371201bc8af012232d43618647012a00dc81883d702a900de4578cb50d86191c65780a3006e02d205dc64707960b5405ac3dd0111028e3618749150616acadf8c40812b22bc0488cb50d86190c3988635196e428404a8caf011e1ecc5c386d30f42211c620859d0032511c9688a82812b18fc05190a111b622bc0488cb50d86191c1e580b5036a0f7404a8088816b18fc05188af0d86191c1e586350e9226dc197876b0e8a02d426c8e6901c60064098952b2af502d619780a5855e0222051c00300d902463578cb7025e1abc65b89b7011e) (ReplayFast.packedGroup 6 0x22c047839b070e4fbca668c34811f4d4c644408bac22014a043c01714ed0176004801706ea027c956808a80ab005c0048c33002e00241cd8c8680a7017400b8055001200c43a390a111b2021c375805304c22b0c8908bca80a700c404a800900a5021e00b8055001200c404a940100ba4dfc0b794aa80bb1d3c00b8b6914ca4f8c3668e1680ab00c49568094807f303c9d2855f23b1002602a8017001201742028055002e002402e803f011e021c2b68206810f015400b8009011e00c404a81a900aa005c004805d007e143c0478273010d02560088241002e1d1c0b9809b16d248145324079802e1d1c05e8bb0807f02d402a80170012017403c813300aa023c03c80950fca0ce401f8267016100fe0478055001200fc00b93d5006203042e380ba818309cc00b8d1f17620c0c1094095811e015401f827300f2005ca00809526fd02f60748aac80f3023c00b805500121dc4422815f0ef2236443c80bd007e09cc060839f2a2601e40478055001202f401f82730092030600b877102be21149ea90b6807f108401f8042817b015400b80090ee2057c42293d500ba004405e8e890dce1a44af6946d28e102f6061808f00aa005c13990b6816718d44c0408f80aa005c004805d01660d6c36980c3011e2a5c05a80bb04921b4c54b801705be17043698a97002e02f42e3802b23324e0c55e8375024e2c0a05ec01718de1b149c18aad049e2c0a05dc01700aa00249ea80bb0eea2384454959f017a0e6c1a78c18817b005c1a78c6e8177002402a80172b9d02d602a80170012101402e408f80aa005c004805d080a005c02a800927aa00643698635016a02ec9d280bd0b9a1dd498388d90db6224404740bd802e02f205dc019016a015400b80bb017b0e6c63740bb81662a5400c80b5002e015400493d50da618d4268839b0056211c3ba40b5802e015400493d500ba02cc1ad86d30c6a1d1c5f08c19019a1dd4268857b108e299454a8c2a8167015400b96ad00130cbc0598055017600249b88042801302ec02a80b3016a09cc004801726e206943ef8a4f1d92544a05dd2ad00aa02d400b80b304e618d43b590a111b21d1c9b88a7901763d9c60788aa8177005c53c93a509f102d6059906d0d220102059d22f00820ffc53640af982e093c008400980120156368804103561c140bf89a300aa1c14020806125921b440bf81ab049a009c131951501da3bd44d183cb2b1a005431940a5802a257a050caa5220e563c9c84095802e069453c4087802e293c9bf4079802e534ca648087071a01e45d84087802e300c556407b8082077c068833d002101e62d585c7098a06bcb3c40499baa518c10b95410f3a1d0c39e930522a100c603c80490e0a028c9a18041006217b40518fb90e0a4dfc4a6858d153501e6024801715fe06940504049806217b400b884500f201ec51e8aff165600c42a0874f0ee6235c7c78017010e0254a898a51009202861c88b10812b00c43a7877311ae3e3c00b8383070a2c440248adc810f005c018874f0ee6238445488df0f8e01040e58abf094a4daca1385c7169e101459a407b806217b44228705010e2bdc56785410ec2021c0188af70e0a2b3c03c807b0f2a0e245798c0315f200c42a0877911be1f1c020809503961294a138405160102563828024810f01e403d87050062021c3ca8383070a2b54568854118062b5c04a8025039502563bc88df0f8e010401884a5284e101404a408783561c1402080310bda2114043937f129a17d40fa854104c60064800845d18a1021e38280310bda211454d937e80f71c1401885ed108a28dc9a18a2f0a821d8203cc017033e01e49a183870e0a2bfa03cc0310bda211400b807915fe2bdc38285412a261b345674079806217b4422801700f2072c03d8541010e544c1c88b1114a206241cd8aec810f01e40e5804103561c14042c697025501ee00b874716561b5402081ab0e0a1a5c1208ad50c5e06548ca40798062005c379807916561c143a78a9b20e901e601885410bda2114362951280b354640504031802e01e402c803116220e54576403180f2016403d87050062021456840318e9e010400781cb140a15b40d582410da21c143638087134642840c588d911be00c458987c72742509c2e0849d29ce4d343ff40878356090431786d10e0a01043a383cb0166060c51a8395146101ee03c8059161e0e5457540598082005403d81ab0e0a095412692c923ea072c9568adb0d8e0694422805926fd01ee00b92ad168d01e603c95c30212069485088d910f257749568b33108a063203cd0a111b64dc400b874700f22c4451a870501d22b4203cc01700f20e4457f4079a6e20104382934d00f228140078a9b25324dfa03cc7052142236c9b88747147603a456d406184aa06aa02cc385005500e62ce8e851089005e00b805900c21cfc3a184db09b200e400886d3049201e403b40398072090403d4039a142016400b88d9115e1b2401c864680f7018452f805880c3016431f806100f6501c0da407980f2036203ed13d023d0186830805980b20b147b08059036a005c057863f00f64284091814d04320504043807d0b760744b2285ad07ba1b2499086d322fa236443382af08f20cc4199849d017a210cae24059a1422364457887900c20162047d5991ef501be2ce91d7108901865eb81b080b3)))) (q (q (ReplayFast.packedGroup 6 0x62099c5df003104c62db8018825f16d400c412b8b660062094c4df0031049e364829281b313ac06c412580b60612087c6d3021d04862d391e681af169c06b411f8e924b3a08ed53907d103c62528db5118a1cb446340d9908a168454b8018819303c406c8685019104668e480f8822f02841ca8056822b01fc1cd8054822712840aa410b803e0e6c01c409383220062004c00901250036004800c820f00240b3405180120142082c00902b9040600493b881ff00240a440fd80124b8a070c00901c103ee0048f1681f300240de40f7801248da07ac009256d03ce00489f481e30024a2d40ef80124b6a076c00904f503ae00483b281d300249c040e580121aa2071c00906390376004810481b3002408940d380122f3a067c00929bd033600495228197002469640c980125022063c0091429031600489fe818700244f740c1801228b205ec009139502ee0048cee816b002469240b18012307a057c00918e9028e0048d1a81430024626409b8012331204ac009199502460048aca811f00245fc407f8012304a03dc009169901e60048baa80ef00245e9406780122e4a032c0091a7d01860048c3080bb00245c040598012323a02bc00917cd01560048c6a80a700244d3404b80122db2021c009187501060048a8e807f002453e403980122c12018c0091675009e0048ae2804b002458b401f80122bc200bc00914d1004e0048b2e80230024553400b9a1a002600987050022005c9b896ad0082004400980250f3a048c8d8938726e2002400b8375001601fc606400b804a428447088a900261b4c00f879d002215042d380270032030c127824916061704005930703f61b6c475811b03220742013c77911c222a446c889110f2007c012879d002250e42e284cb0212019200fc011002e007c018802b0736009a018c011002e2a54623839b26e22fca00fc039003e002400b8391190d007e009801126420e44018801719121b1400f40398022005c015838f004f4dc461540258022009400b93712d5900966ea801080470c4c048401f860e04f2009c025003e004c00b8023004e2f8461a838507222fcc867859d2a59009e00f8011002e0e6c1ca8049188d008e0118025803e004c00b84b4804700240098031002e007ca1a8c87073630ca00fc0110146007c01380110046009489a80092142237c3e381ab0482004c01f8ba900722e9a01fc00900620e145ec8c690096319a00fc027007e00440119135070a00ac2a080252142236443c81ab07d24b2400f801d803a006201fc0270022008c0128013007e2f941cd8b7e807f004401191350012428446f87c7073e067c01c8bc5129e150407d40398dba01740098db5091d009e0088023226a21140088023004a004c02a937e8047004401185bb001201640d5862f0da24b243b8804100c2093439b80ab011a009c0f88aaa804f0cf45d240238ee2004c0088059214223643d986d125a2006405188450c5e008c0648f608047004c3a38cdb00aa22aa00fcc512622116c800401d88ae098c7d14013a6e2004600f800900a6004c368862f0e0a09b400e802319a6009c00f92c900c200441268041003a2edc3828013001200c4050937e804f47741c8836480470da4ae187b12149007600480530026007c368862f04da00441268705003a570c39b955300ad007600e8011003e093403092c9214223640208747004600e445540238026007c382801d0046428446f87c7001200c4a5086dd286a04f46da80671715008e9ae88c126fd0076009801f2592014c008862f11921c1485088e11152236c3a3879323ba1b1401186cd14a600745e34023976a03a4558401f8026008c029801f00860cbc05786d3254a004412480411432045c89c81e707f5008e011801f002600243b8869f002e014c85088d900821d1c54488ab0d8209cc09c917d00f657741b5856d1eaa0e44ac54023803e004c00487710d3e00440208017181e24549fd803f00f63b5c19e8fd0803f005c85088db0e8e007c36086d3149e06a43e0401f802e014c68880130022428446d874722fa007c1398dbd226e293c99a913f0f8201dc54b9400803f05d4029401380a60dac009801f0012010425980110d9e1eb466a824900a60cbc05781d908a6404498f84b30d9e15b408b802312560af46cc4023828e056a00fc01300a60cbc05787050d9e428446c8891002e1dc4a00801f00320dac83095dd1432045c2df8d150bc204242bc8f5713ce112c18a916c803f014c1b5801300a60cbc00f867d1d5624e200fc01300a640440088249065e02bc38286cf001200c400b8771004e007c011863b28be43a4414815f057a0d740a98850804f014c80881090022092419780af0e0a005c3b88079286603d401395dd13cd01e60298009258e29b2009c01300f2010c0088053011e010203cc0130d9e004402980411a2247f42ce8079011f4b24045c24d010e44e203cc01100a6428446d88d9002e1d1c52789e911561b6caee86eb284201e2043c02303ea44da009c6cf0022014c020800f226e374c0ea80770e7e1ce431e9151002644e2042d5bd2b861ebc88b405d9b6a00aa02ac31707360d92029c04100a606ac382808500c20154126862f2592009c36883fa80ab0054029870502d5014e00b96ad034a0154043805d0bda014c369806f27b6237c3e3874f002e) (q (ReplayFast.packedGroup 6 0x2a544224007800e042c0038013000a56f4ae1824104a2042400695dd006213240934007800e0024002800b2b7a094400695c3021209241208d11021e1b4c06c800f00224ab4004809307ba049c82d84c9118e36d40514011800a043cade8251001a0904197836900121db401192d501f1001e002800b004e4ab400480052b863444ade824901861b4c007806f00aa1bcc128800d0482024c08b800701e24a9c2e385c5070e02ec0388010801f1b74007805101f21ad404c400b822a00cc1cd80090de600bc1208251001a00a405b88b510fe22b445c88af006645e407c802b001643ac36d80b3015d00ce0178251001a09041ee80b7116a22bc43688c7001200a403086d31186056c6da402f80121bcc0028093005e4154006803700fe0f74369802900c200cc25288c70df21b6c00780b3089650ec0584037805204540048005005e00cc005810f0da6003c1e089708017231c00480930df20e6c0054033800a415400683dd108a024c873905a805f001407c92ad005e0034039800900c2080403f402f877a0012013c009000a1d2c39480970026094482a92ad2b7a03e4003807f0dba1d7a007c6db0dba0462005c4a500550026002800b0f5e024c0078029005e009c1a381090012004c03d8b25024200c2004c005041e5844ade810d067e52bc006832b005e1d6c00483ff12e1002604980f9001201fc058804b01ea1872013c00b001e00a4002820f2c2200cc0868087004e093412a95de804f002c0078029007600bc42280050f5e58440498097006e009c03d80311ff20e1401c40378016003c0148033005e00dc058804100c100de00280332c22043401b820e8083002c002800f005200ec04b87af108a58440498ff91baa038a01dc005041e5844019810d005e040459280378012100c47b4033800a58440428005041e584401795c30212022c00287af0126030c063891702420312017c005041e00540178697006600ecb2d402f800a083cb0882db021a100447b400b801600bc048838700b100be9b88154801f0dd4002400b801616b43a580c1000a024c477887f001e00a40328155005e003407590eb02c602d4011cd11004500be0aa800f000a0944ade4029a55a0012007c005005209040074029800a003c002800b0b5a1d2c049807700521b4431788ab11f600dc04881830cee01641e5828d07364654ad18043255a00bc36d8065265602d201bc077005209541268005001616b43a58093006e03e43ab86d10c5e23a444780c1226a019408e873707ee04dc055804702622aac046806a806f1b4410780c12832268c12680a48053072c005874b012616b446988b3001a03ac4b1400fab7a0552002c00f025e03340ae8005012a0102012c6d12831001600280a1004a0904014402582ba03bc0508093001e0324012815d01921d2c04987c1116200a412880b7001900a61cd8bf1011d00963a588ab118e009403380dd236a03e40148241048600343689419009900a63a58799108235d2002c15f07161d2c0ae80c90126296c8b5882b10a6231c43d80cf065e000c07b830725ae07f41b595dd072202bc1cb84c91cd613cc79280f90ed600d41af800d04b2376c14486df0009008e197807d01aa3bd2007c00f006e003404b802300aa02840ae80c901de0f7404988d311664ba407c83950052015a011c0cf26e2003c01b80970046033c077809301920334477887f006e00342658bd70475008e01180cc806f1b5c0734023801e008c0b4800d020a00a40674023801e05ac1c88022805348bc041402387ba18fc00786d70f4216b402f8093017a026c0678003005203e49748991116a03bc43f90eb006e01c40114029880a00a407f8e5880bf1eb409592ec801f03dc0ae80c901da003c006809701120204033804107ba017c0a986e2810305740408095872200fa040c09302ba03b4064800f012e03dc00680fb0f3221041c880811269022603c808902ae0042007c15d01da03dc049800f012a01e4044801101fa001c18080d3040635747d687bf1aa24d6c6a6409582ba03dc04980e5001e03b404a808f00061a5c047809b01ae0dac01d803681cb003c076874b02ca034e06488ab10a60e4485a803f040600aa04ac349019d024e04980e901a62534366805d02ce083c00a81f52091024e0b7809480e31db4094832f049e3b1408d809327cd008e0948071026a04cc0114071826201c400c813b0272008a04ac0e5012a0e440a140e5877a0392073c0f301cd05be364816b801a05a612883ea82cf0e44033416587220172039c3750011006e00d811120c2083c067401b80e61014088854d2032006c0b281a501d90596088854d2032032400680f90c4a006c069891f09ae0f2caed4163801a295407c40958d8a02520a1c6c500b104be04a839100b1045e00384a5001504160ae80f90b3a03bc08b812f0d9204141ee8a54820b1b2407786250b3a04142dc839b163e154403f410582860e44082412f81de04bc066899101f1045e07c859d01de18943648b1f04822fc408b415f82122864067415da6e2033a026c04d0dfd056e36d86dd089604620aac04307360162040c08100b9054e22592f101f1053621181548293106c0aa41478a7205520a2c53f02a9050e2ba85be827b15d42f340198b2a006209dc455003104e60c78018826f115c00c41358bba) (ReplayFast.packedGroup 5 0x5a82008c0052d5a003c08885031ec200b4a588f44801f0014b5690e300122f3400786930d362f8c0088dc5013e09844888015002e17c41fe812d2d522154009401791fa44645fb4015800a1a4c5f190e3013e0984488869b002a0c841fe812c802b001434990e328a6006c7b085591e5a11041ee8f4280230014b56800f0d262f8c3128009179a04441488f60801f0014a448dc500122f3408885711ec200362998f54801300140078fc7001a002481893590d3215ac9f892ad0482438c5f196ad0002098400896a916b6004c88c800526ca22bc46388b710b61ea496b8f81058e047a009cdbb17ed0046002800d255a003c8188be321c600249ac800104c224447e386992d5a18943038dc50f5215ac3c5873d0682042406881eb1ec1003e002800d255a181c6e28007022215bc47a8f610ec601b46cf94b12c323d0c0a48f4c801b3e2c002400b86060c0488d4009813a0012003c0070012037c0054009800a423c00481710246138488e813f039d0026004800ba23a583a004c005001204448478003041e02a406d80630016181c2ae90f90f3a527c00780050152527c30380ad014e44bc09e812907825454479400b800a036c05680a900163ea48d9812b037d002e002800b01b602a4088908f0006083c30c800d08e2003e5e68003041e3d8488881451c5a3b3c2f98f4c801b036c00580630152029c001817d029e00849e2400b815205b41a091bf041e000c0ac911080130014088874d108a0024005873d0e821e343c481610f360d1c120804f223a029c3898655245a000c1078bd51ec25ab401686c91fb9002e80b800480130014281803d02da01a47e680ad0825001e1bc8005800e001483080ce800f0694002c005041e001c00486f3001e0da4006803501f21b74005874b020e35bc6b680792dc246441818d66801700240078005041e0da4006803501f21b743ab832f2b86001c00880e30016024c45590f705ae231c2e0879d0f621bec17c83ab02a246dc91f8833002500360028007001e56f4008832f06d20024005824101c6003408f80f92bce5782007c0070022002400a8097001e012c00b801f01c24a42007c39b001d005600c80f9000a001c107810d0d3a0dd400a833f07fe3e8a00cc0090dba003c004800b000e00641cd804b00fe0e143a591ba8033003c1cd801e8027032c00c4011800a0dd4aa08217024637540a0917f0755003e02a8009000a001c007803900a601740088013226a0474015844b003a4e5405f88948027001c024800480235504002400f80aa1d2c0058005041e001c004803f01c600e402e85e5236a4a4400680f904820092005c0c9000a))) (q (ReplayFast.packedGroup 3 0x4a84190812d07724aea000c00500122f340888f6121c6003c0038011028a002c0069453000a00047968d8b050215743288f29029258647954011800a016cab4869922a60c84006d45329e9001e00281111ec2003c0048bcd000e3b3434c8571001a3712005c00f001655a4008400b800a003c02d90e306425aa40058d9680230014007805b00122f3425d81131b39003e00281112d5a003c7b0802d002600140088be3008a003c0048bcd0976044c7a04013801e0fba008c005001e197c00886a10f4e43e4002800f2d5a438c00481111b8a1d745e681470c4a21147b0802d099213bc43e88b310c222f4322814d04fe) (q (ReplayFast.packedGroup 1 0x4197876706c20d7c0a58b9524ea02e4a3e4001800a003c000870d024a040c0bc868b0c5a1e6c126825500ea19541dc95de80030014007805b0002) (ReplayFast.packedGroup 0 0xa0de40028287000a00040019153000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37962 : (runProg 6 (evenMask 217) (s37962,get4 s37962 0) p37962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37962 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z773,Z4625,Z773,Z773⟩,⟨(R u99 Z1796 99),Z5447,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2480 u64 64),Z6976,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u38 Z267 38),Z3716,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z976,Z4981,Z976,Z976⟩,⟨(R u7 Z1987 7),(R Z5567 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2657,Z7289,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z3914,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1193,(R (R Z5110 u84 84) u93 93),Z1193,Z1193⟩,⟨(R Z2183 u122 122),Z5772,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2905,(R Z7578 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u76 Z597 76),(R Z4372 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1472 u61 61),(R Z5233 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2321 u61 61),Z6761,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3114⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z803 76),Z4688,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1839 u35 35) u52 52),Z5481,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨Z2506,Z7024,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z315 7),Z3756,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨(R u38 Z2041 38),Z5609,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2715 u84 84),Z7348,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4135 u84 84) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1230 u84 84),(R Z5135 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u99 Z2223 99),Z5805,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2927,(R (R Z7650 u28 28) u52 52),Z2927,Z2927⟩⟩,⟨⟨Z653,(R Z4411 u93 93),Z653,Z653⟩,⟨(R u31 Z1614 31),Z5269,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u62 Z2354 62),(R (R Z6846 u28 28) u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3534,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,Z4922,Z864,Z864⟩,⟨Z1860,(R Z5512 u93 93),Z1860,Z1860⟩,⟨(R Z2581 u52 52),(R Z7058 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R Z2080 u102 102),Z5630,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2772,(R Z7413 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z519,Z4207,Z519,Z519⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5167 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2254,Z5854,Z2254,Z2254⟩,⟨(R u121 Z2962 121),(R Z7743 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z680,Z4443,Z680,Z680⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5290,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2401,Z6897,Z2401,Z2401⟩,Z3323⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3656,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z926,Z4958,Z926,Z926⟩,⟨(R u38 Z1931 38),(R Z5543 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2634 u35 35) u52 52),Z7163,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3863,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5070 u84 84),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 Z2123 121),Z5691,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2834 63),(R Z7488 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z581 76),Z4332,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1390 u95 95),Z5212,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2280,Z6337,Z2280,Z2280⟩,⟨(R u57 Z3034 57),(R Z7810 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4563,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z5425 u93 93),Z1740,Z1740⟩,⟨(R Z2448 u127 127),Z6929,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3447,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z782,Z4641,Z782,Z782⟩,⟨(R u99 Z1805 99),Z5465,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2488,Z6988,Z2488,Z2488⟩⟩,⟨⟨Z294,Z3725,Z294,Z294⟩,⟨(R (R Z995 u28 28) u52 52),Z4985,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2007 71),(R Z5574 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2693,(R Z7297 u28 28),Z2693,Z2693⟩⟩,⟨⟨Z440,(R Z4068 u93 93),Z440,Z440⟩,⟨Z1201,(R Z5117 u84 84),Z1201,Z1201⟩,⟨(R Z2188 u122 122),Z5780,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2911,(R Z7591 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z620,(R Z4384 u93 93),Z620,Z620⟩,⟨(R u62 Z1515 62),Z5239,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2330,Z6776,Z2330,Z2330⟩,(R Z3119 u122 122)⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨(R u1 Z817 1),Z4704,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1846 99),Z5486,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u57 Z2516 57),Z7028,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3762,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1083,Z5021,Z1083,Z1083⟩,⟨(R u38 Z2046 38),Z5614,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2746 117),(R Z7357 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4167 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1234 u84 84),(R Z5150 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u99 Z2232 99),Z5818,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u57 Z2935 57),(R Z7689 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z658,Z4421,Z658,Z658⟩,⟨Z1652,Z5274,Z1652,Z1652⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6879 u52 52),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z895 90),Z4927,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1870,(R Z5516 u93 93),Z1870,Z1870⟩,⟨Z2590,Z7068,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z340 7),Z3828,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,Z5049,Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z5645,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7440,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4227,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1341,(R Z5173 u84 84),Z1341,Z1341⟩,⟨(R Z2267 u12 12),Z6017,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7755 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z689,Z4463,Z689,Z689⟩,⟨(R u65 Z1704 65),Z5296,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2409 63),Z6901,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3674,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z942,Z4964,Z942,Z942⟩,⟨(R u38 Z1939 38),(R Z5548 u93 93),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2640,(R Z7186 u52 52),Z2640,Z2640⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5094 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2131,Z5755,Z2131,Z2131⟩,⟨(R u117 Z2854 117),(R Z7499 u52 52),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z585 76),Z4343,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u90 Z1421 90),Z5216,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2284 76),Z6513,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3058 121),(R Z7844 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4571,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1753,Z5431,Z1753,Z1753⟩,⟨(R Z2452 u127 127),(R Z6936 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),Z4663,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5470,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2497,(R Z6995 u28 28),Z2497,Z2497⟩⟩,⟨⟨(R Z298 u102 102),Z3735,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1044,Z4992,Z1044,Z1044⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5588,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2698,(R Z7333 u28 28),Z2698,Z2698⟩⟩,⟨⟨(R Z462 u12 12),Z4096,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1210,(R Z5121 u84 84),Z1210,Z1210⟩,⟨Z2212,Z5791,Z2212,Z2212⟩,⟨Z2916,(R (R Z7595 u28 28) u52 52),Z2916,Z2916⟩⟩,⟨⟨Z632,(R Z4392 u93 93),Z632,Z632⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5244,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2339,(R Z6808 u28 28),Z2339,Z2339⟩,(R u62 Z3190 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z4906 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1850 99),Z5492,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u121 Z2541 121),Z7033,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3778,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1097,Z5026,Z1097,Z1097⟩,⟨Z2064,Z5619,Z2064,Z2064⟩,⟨(R u117 Z2758 117),Z7371,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4180 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5157 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2242,Z5825,Z2242,Z2242⟩,⟨(R u57 Z2945 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z666,Z4431,Z666,Z666⟩,⟨(R (R Z1656 u94 94) u95 95),Z5279,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6887,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z908 90),Z4932,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1897 u53 53),(R Z5523 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2602,Z7078,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z344 7),Z3833,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),(R Z5060 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),Z5665,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7451 u28 28) u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4235,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,(R Z5180 u84 84),Z1369,Z1369⟩,⟨(R u76 Z2272 76),(R Z6061 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3020 57),(R Z7762 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4477,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1715,Z5305,Z1715,Z1715⟩,⟨Z2423,Z6917,Z2423,Z2423⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,(R Z4970 u93 93),Z961,Z961⟩,⟨(R u38 Z1946 38),(R Z5554 u93 93),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u99 Z2645 99),(R Z7236 u52 52),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u1 Z401 1),Z3877,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1167 71),(R Z5100 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,Z5761,Z2159,Z2159⟩,⟨(R Z2876 u127 127),(R Z7512 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z589 76),Z4348,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1427,(R Z5223 u93 93),Z1427,Z1427⟩,⟨(R u76 Z2288 76),Z6677,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3071,(R Z7848 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z736 71),Z4596,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u102 102),Z5436,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2461,(R Z6949 u28 28),Z2461,Z2461⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z797 76),Z4676,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1829,Z5475,Z1829,Z1829⟩,⟨Z2502,(R (R Z6999 u28 28) u52 52),Z2502,Z2502⟩⟩,⟨⟨(R u7 Z308 7),Z3741,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1053 117),Z5000,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5592,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2706,Z7340,Z2706,Z2706⟩⟩,⟨⟨(R u76 Z470 76),Z4111,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1223,(R Z5128 u84 84),Z1223,Z1223⟩,⟨(R u99 Z2217 99),Z5799,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2923,Z7639,Z2923,Z2923⟩⟩,⟨⟨(R Z649 u93 93),(R Z4399 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u31 Z1564 31),Z5251,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2346 u125 125),Z6835,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z4913 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1854 99),Z5501,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u121 Z2548 121),Z7048,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3784,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1101,Z5033,Z1101,Z1101⟩,⟨Z2076,Z5625,Z2076,Z2076⟩,⟨(R (R u117 Z2767 117) u125 125),Z7389,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),Z4196,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u90 Z1316 90),(R Z5162 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2247,Z5838,Z2247,Z2247⟩,⟨(R u121 Z2955 121),Z7727,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z676,Z4437,Z676,Z676⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5285,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2386 126),(R Z6891 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3319⟩⟩,⟨⟨⟨Z160,Z3618,Z160,Z160⟩,⟨Z917,Z4953,Z917,Z917⟩,⟨(R Z1919 u102 102),(R Z5527 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2610 u122 122),(R Z7133 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z3859,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5065 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z5672,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2816 126),Z7482,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4316 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1377,(R Z5190 u84 84),Z1377,Z1377⟩,⟨Z2276,Z6273,Z2276,Z2276⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7768 u28 28) u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z705,Z4556,Z705,Z705⟩,⟨Z1726,(R Z5421 u93 93),Z1726,Z1726⟩,⟨Z2432,(R Z6922 u28 28),Z2432,Z2432⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3708,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4974 u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u38 Z1950 38),(R Z5561 u93 93),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u99 Z2649 99),(R Z7256 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R Z5106 u84 84) u93 93),Z1182,Z1182⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7526 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4360,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5228 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2316 u61 61),Z6719,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4611,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u102 102),Z5441,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2472,Z6965,Z2472,Z2472⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,Z4627,Z774,Z774⟩,⟨(R u99 Z1797 99),Z5448,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2482,Z6978,Z2482,Z2482⟩⟩,⟨⟨Z268,Z3718,Z268,Z268⟩,⟨Z982,Z4982,Z982,Z982⟩,⟨(R u7 Z1992 7),(R Z5569 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u99 Z2658 99),Z7293,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4051 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1195,(R (R Z5112 u84 84) u93 93),Z1195,Z1195⟩,⟨(R Z2185 u122 122),Z5774,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2908,Z7584,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z598 76),(R Z4375 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u62 Z1504 62),Z5235,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2323,Z6764,Z2323,Z2323⟩,Z3115⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,Z4699,Z808,Z808⟩,⟨(R (R Z1842 u35 35) u52 52),Z5482,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨Z2507,(R Z7025 u52 52),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),Z3757,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5016,Z1077,Z1077⟩,⟨(R u38 Z2042 38),Z5610,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2716 u84 84),Z7349,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4136 u84 84) u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1231 u84 84),(R Z5136 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u99 Z2224 99),Z5808,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2928,(R Z7651 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z654,(R Z4412 u93 93),Z654,Z654⟩,⟨(R (R Z1632 u28 28) u64 64),Z5270,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6861 u52 52),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z877,(R Z4923 u93 93),Z877,Z877⟩,⟨Z1861,(R Z5513 u93 93),Z1861,Z1861⟩,⟨(R Z2582 u52 52),Z7062,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3825,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,Z5042,Z1112,Z1112⟩,⟨Z2081,Z5633,Z2081,Z2081⟩,⟨(R u62 Z2783 62),Z7418,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z522 76),Z4215,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5169 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2256,Z5855,Z2256,Z2256⟩,⟨(R u121 Z2963 121),(R Z7744 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z682,Z4447,Z682,Z682⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5292,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2402,Z6898,Z2402,Z2402⟩,Z3324⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3670,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z935,Z4959,Z935,Z935⟩,⟨(R u38 Z1935 38),(R Z5544 u93 93),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2635 u52 52),(R Z7168 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3864,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z5695,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z2842 63),Z7490,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z582 76),Z4336,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨(R u76 Z2281 76),(R Z6409 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3046 121),(R Z7813 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4564,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5426 u93 93),Z1741,Z1741⟩,⟨Z2449,(R Z6930 u52 52),Z2449,Z2449⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3451,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),Z4643,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 Z1808 99),Z5466,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2489,Z6989,Z2489,Z2489⟩⟩,⟨⟨(R Z295 u102 102),Z3729,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z996 u28 28) u52 52),Z4986,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5575 u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2694,Z7302,Z2694,Z2694⟩⟩,⟨⟨Z447,Z4071,Z447,Z447⟩,⟨Z1203,(R Z5118 u84 84),Z1203,Z1203⟩,⟨Z2189,Z5781,Z2189,Z2189⟩,⟨Z2912,(R Z7592 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z621,(R Z4387 u93 93),Z621,Z621⟩,⟨(R u62 Z1516 62),Z5240,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2332,(R Z6796 u28 28),Z2332,Z2332⟩,(R Z3120 u122 122)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3509,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4723,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1847 99),Z5488,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u57 Z2522 57),Z7030,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3763,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1084,Z5022,Z1084,Z1084⟩,⟨Z2047,Z5615,Z2047,Z2047⟩,⟨(R u117 Z2748 117),(R Z7358 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4168 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1235,(R Z5151 u84 84),Z1235,Z1235⟩,⟨(R u99 Z2233 99),Z5820,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u57 Z2937 57),(R Z7692 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z660,Z4423,Z660,Z660⟩,⟨(R (R Z1653 u94 94) u95 95),Z5275,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u62 Z2364 62),Z6884,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z4929,Z897,Z897⟩,⟨Z1871,(R Z5518 u93 93),Z1871,Z1871⟩,⟨Z2596,Z7069,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z341 7),Z3829,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),Z5054,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z5650,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2790 62),(R Z7442 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4231,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u31 Z1353 31),(R Z5175 u84 84),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2269,Z6029,Z2269,Z2269⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7757 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z693,Z4464,Z693,Z693⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨(R u63 Z2411 63),(R Z6907 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3351⟩⟩,⟨⟨⟨Z194,Z3675,Z194,Z194⟩,⟨Z943,(R Z4966 u93 93),Z943,Z943⟩,⟨(R u38 Z1942 38),(R Z5549 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u99 Z2642 99),(R Z7200 u52 52),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5095 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z5756,Z2136,Z2136⟩,⟨(R u117 Z2855 117),(R Z7502 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u76 Z586 76),Z4344,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5219,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2285,Z6521,Z2285,Z2285⟩,⟨(R u121 Z3059 121),Z7845,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4580,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,Z5433,Z1754,Z1754⟩,⟨(R Z2453 u127 127),Z6940,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z794,Z4667,Z794,Z794⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5471,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2498,(R Z6996 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z302 7),Z3737,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1046 u53 53),Z4994,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2018 71),Z5589,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2700,Z7335,Z2700,Z2700⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4099,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1212,(R Z5122 u84 84),Z1212,Z1212⟩,⟨(R Z2213 u35 35),Z5793,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z2920,(R Z7596 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z638,(R Z4393 u93 93),Z638,Z638⟩,⟨(R u31 Z1558 31),Z5245,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2342 u125 125),Z6814,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u62 Z3191 62)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R Z4907 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1851 99),Z5494,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2542 121),(R Z7034 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3780,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1098,Z5029,Z1098,Z1098⟩,⟨Z2073,Z5620,Z2073,Z2073⟩,⟨(R u117 Z2761 117),Z7372,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4183 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5158 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2243,Z5826,Z2243,Z2243⟩,⟨(R u57 Z2946 57),Z7707,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z667,Z4432,Z667,Z667⟩,⟨(R Z1658 u94 94),Z5280,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2377 126),Z6888,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3615,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4934,Z909,Z909⟩,⟨(R u117 Z1909 117),(R Z5524 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2605,(R Z7097 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z361 71),Z3839,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R Z5061 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2097 57),Z5666,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7463,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4243,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1370,(R Z5181 u84 84),Z1370,Z1370⟩,⟨Z2273,Z6081,Z2273,Z2273⟩,⟨(R u57 Z3021 57),(R Z7763 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4485,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u38 Z1717 38),Z5310,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2428,Z6918,Z2428,Z2428⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4971 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u38 Z1947 38),(R Z5556 u93 93),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2646,(R Z7246 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z402 1),Z3878,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),(R (R Z5102 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,Z5762,Z2161,Z2161⟩,⟨Z2878,Z7517,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z590 76),Z4351,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u76 Z1430 76),(R Z5225 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2289,Z6713,Z2289,Z2289⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7849 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4599,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u102 102),Z5437,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2463,Z6955,Z2463,Z2463⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3471,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z800,Z4683,Z800,Z800⟩,⟨Z1831,Z5476,Z1831,Z1831⟩,⟨Z2503,(R Z7000 u28 28),Z2503,Z2503⟩⟩,⟨⟨(R u7 Z309 7),Z3750,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1056 117),Z5012,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2023 71),Z5595,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2709,(R Z7341 u52 52),Z2709,Z2709⟩⟩,⟨⟨(R u90 Z472 90),Z4115,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1224,(R Z5131 u84 84),Z1224,Z1224⟩,⟨Z2219,Z5800,Z2219,Z2219⟩,⟨Z2924,(R Z7641 u52 52),Z2924,Z2924⟩⟩,⟨⟨(R Z650 u93 93),(R Z4400 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5252,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2347 u125 125),(R Z6837 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3530,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z4914 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1856,Z5506,Z1856,Z1856⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7054,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3787,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1102,Z5034,Z1102,Z1102⟩,⟨(R Z2077 u102 102),Z5626,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7390 u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4199 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u90 Z1322 90),(R Z5163 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2248,Z5840,Z2248,Z2248⟩,⟨(R u121 Z2956 121),(R Z7728 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z677,Z4439,Z677,Z677⟩,⟨(R u65 Z1692 65),Z5286,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),Z6893,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3320⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3619,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z921,Z4954,Z921,Z921⟩,⟨(R u38 Z1925 38),(R Z5529 u93 93),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2611 u122 122),(R (R Z7135 u28 28) u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3860,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5066 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 Z2117 121),Z5673,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2825,Z7483,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z578 76),Z4319,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1381,(R Z5208 u93 93),Z1381,Z1381⟩,⟨(R u76 Z2277 76),Z6281,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7804,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z707 7),Z4557,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1727,(R Z5422 u93 93),Z1727,Z1727⟩,⟨Z2434,Z6926,Z2434,Z2434⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3710,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z969 u67 67),(R Z4976 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1977,(R Z5563 u93 93),Z1977,Z1977⟩,⟨(R u99 Z2651 99),Z7283,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u65 Z422 65),Z3882,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,(R (R Z5107 u84 84) u93 93),Z1184,Z1184⟩,⟨Z2173,Z5768,Z2173,Z2173⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7529 u28 28) u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4363,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1439 76),(R Z5229 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2318 u61 61),(R Z6729 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3102⟩,⟨⟨Z758,Z4612,Z758,Z758⟩,⟨(R u99 Z1792 99),Z5444,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2475 u64 64),(R Z6969 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),Z4628,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 Z1799 99),Z5451,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2485,(R Z6980 u52 52),Z2485,Z2485⟩⟩,⟨⟨Z287,Z3719,Z287,Z287⟩,⟨(R (R Z992 u28 28) u52 52),Z4983,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z5570 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u99 Z2659 99),Z7294,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u65 Z431 65),Z4064,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R Z5113 u84 84) u93 93),Z1197,Z1197⟩,⟨(R Z2186 u122 122),Z5776,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2909,(R Z7586 u52 52),Z2909,Z2909⟩⟩,⟨⟨Z599,(R Z4376 u93 93),Z599,Z599⟩,⟨(R u62 Z1509 62),Z5237,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2325,Z6767,Z2325,Z2325⟩,Z3117⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z4700,Z811,Z811⟩,⟨(R (R Z1843 u35 35) u52 52),Z5483,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u57 Z2509 57),Z7026,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3759,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5018,Z1079,Z1079⟩,⟨(R u38 Z2044 38),Z5611,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2717 u84 84),Z7350,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4139 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1232,(R Z5148 u84 84),Z1232,Z1232⟩,⟨(R u99 Z2226 99),Z5814,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z2929,Z7663,Z2929,Z2929⟩⟩,⟨⟨Z655,(R Z4415 u93 93),Z655,Z655⟩,⟨Z1649,Z5271,Z1649,Z1649⟩,⟨(R u62 Z2358 62),Z6875,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z880,Z4924,Z880,Z880⟩,⟨Z1863,(R Z5514 u93 93),Z1863,Z1863⟩,⟨(R Z2584 u52 52),Z7063,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3826,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,Z5044,Z1114,Z1114⟩,⟨(R Z2082 u102 102),Z5636,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7430,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u76 Z523 76),Z4219,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5170 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2259,Z5860,Z2259,Z2259⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7746 u28 28) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z683,Z4451,Z683,Z683⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5293,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u63 Z2404 63),(R Z6899 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3326⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3671,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z938,Z4960,Z938,Z938⟩,⟨(R u38 Z1936 38),(R Z5545 u93 93),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2637 u35 35) u52 52),Z7173,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3866,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5088 u84 84) u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u121 Z2126 121),Z5705,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2848 u53 53),(R Z7491 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z583 76),Z4337,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1392 u95 95),Z5214,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2282,(R Z6441 u52 52),Z2282,Z2282⟩,⟨(R u121 Z3047 121),Z7833,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4567,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1746,(R Z5428 u93 93),Z1746,Z1746⟩,⟨(R Z2450 u127 127),Z6932,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z785 76),Z4651,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5467,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2491,(R Z6990 u52 52),Z2491,Z2491⟩⟩,⟨⟨(R Z296 u102 102),Z3732,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1023,Z4988,Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R Z5579 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2695,Z7303,Z2695,Z2695⟩⟩,⟨⟨Z458,Z4084,Z458,Z458⟩,⟨Z1205,(R Z5119 u84 84),Z1205,Z1205⟩,⟨Z2196,Z5786,Z2196,Z2196⟩,⟨Z2913,(R Z7593 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z625,(R Z4388 u93 93),Z625,Z625⟩,⟨(R u62 Z1520 62),Z5241,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2334,Z6802,Z2334,Z2334⟩,(R Z3121 u122 122)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4724,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1848 99),Z5489,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2535 121),Z7031,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3775,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5023,Z1088,Z1088⟩,⟨Z2055,Z5617,Z2055,Z2055⟩,⟨(R u117 Z2755 117),(R Z7359 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4171 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u57 Z1248 57),(R Z5154 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2235 99),Z5821,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u57 Z2939 57),(R Z7693 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z663,Z4424,Z663,Z663⟩,⟨(R (R Z1654 u94 94) u95 95),Z5277,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6885,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z899 90),Z4930,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u38 Z1873 38),(R Z5519 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2598,(R Z7072 u28 28),Z2598,Z2598⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),(R Z5058 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2091 57),Z5663,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7448 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z535,Z4232,Z535,Z535⟩,⟨(R u31 Z1358 31),(R Z5176 u84 84),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2270,Z6041,Z2270,Z2270⟩,⟨Z3018,(R Z7759 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z696,Z4473,Z696,Z696⟩,⟨(R u38 Z1713 38),Z5300,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u63 Z2413 63),Z6911,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3677,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z954,(R Z4967 u93 93),Z954,Z954⟩,⟨(R u38 Z1943 38),(R Z5552 u93 93),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2643,(R Z7205 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5096 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,Z5758,Z2151,Z2151⟩,⟨(R u117 Z2863 117),Z7508,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z587 76),Z4345,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u90 Z1424 90),Z5220,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2286 76),(R (R Z6561 u28 28) u52 52),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u121 Z3060 121),(R Z7846 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4583,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1758,Z5434,Z1758,Z1758⟩,⟨Z2454,Z6942,Z2454,Z2454⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z795 76),Z4668,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5473,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2500,(R Z6997 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z304 7),Z3738,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1047 u53 53),Z4995,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2019 71),Z5590,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2703,Z7338,Z2703,Z2703⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4100,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1217,(R Z5124 u84 84),Z1217,Z1217⟩,⟨(R Z2214 u35 35),Z5796,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2921,(R Z7628 u52 52),Z2921,Z2921⟩⟩,⟨⟨(R Z646 u93 93),(R Z4395 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5248,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2344 u125 125),(R Z6816 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u62 Z3192 62)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4908 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1852 99),Z5496,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7035,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3782,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1099,Z5030,Z1099,Z1099⟩,⟨Z2074,Z5622,Z2074,Z2074⟩,⟨(R u117 Z2764 117),Z7384,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z493,(R Z4184 u84 84),Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5159 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,Z5829,Z2244,Z2244⟩,⟨(R u57 Z2947 57),Z7723,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,Z4435,Z669,Z669⟩,⟨Z1659,Z5282,Z1659,Z1659⟩,⟨(R u126 Z2380 126),Z6889,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3616,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z910 90),Z4935,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u117 Z1911 117),(R Z5525 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2607 u122 122),Z7123,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3854,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5063 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2099 57),Z5669,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z2809 126),Z7479,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4247,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1375,(R Z5184 u84 84),Z1375,Z1375⟩,⟨Z2274,Z6089,Z2274,Z2274⟩,⟨(R u57 Z3022 57),(R (R Z7764 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4487,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u38 Z1723 38),(R Z5418 u93 93),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2429,Z6919,Z2429,Z2429⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3696,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4972 u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u38 Z1948 38),(R Z5557 u93 93),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u99 Z2647 99),(R Z7252 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5103 u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,Z5763,Z2162,Z2162⟩,⟨Z2881,Z7518,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z591 76),Z4352,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5226 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7851 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4600,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z5438,Z1762,Z1762⟩,⟨Z2467,(R Z6957 u52 52),Z2467,Z2467⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3472,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z801 76),Z4684,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1833,Z5478,Z1833,Z1833⟩,⟨Z2504,Z7012,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z310 7),Z3753,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1062 117),Z5013,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z5596,Z2030,Z2030⟩,⟨Z2713,Z7342,Z2713,Z2713⟩⟩,⟨⟨Z473,(R Z4131 u84 84),Z473,Z473⟩,⟨Z1228,(R Z5132 u84 84),Z1228,Z1228⟩,⟨(R u99 Z2220 99),Z5802,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2925,(R Z7647 u28 28),Z2925,Z2925⟩⟩,⟨⟨(R Z651 u93 93),(R Z4403 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5256,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2348,(R Z6843 u28 28),Z2348,Z2348⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z4915 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R Z5509 u93 93),Z1857,Z1857⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7055,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z334,Z3789,Z334,Z334⟩,⟨Z1103,Z5036,Z1103,Z1103⟩,⟨(R Z2078 u102 102),Z5627,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7392,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4200 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u90 Z1328 90),(R Z5165 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2250,Z5841,Z2250,Z2250⟩,⟨(R u121 Z2957 121),(R Z7730 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z678,Z4440,Z678,Z678⟩,⟨(R u65 Z1694 65),Z5287,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),Z6895,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3321⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3620,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z922,Z4956,Z922,Z922⟩,⟨(R u38 Z1927 38),(R Z5530 u93 93),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2612 u122 122),Z7147,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z3861,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5067 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5678,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2830 63),(R Z7484 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z579 76),Z4320,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1388 u95 95),Z5209,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u76 Z2278 76),Z6305,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z3032 57),Z7808,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4559,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1729 38),(R Z5423 u93 93),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2438,Z6927,Z2438,Z2438⟩,Z3376⟩⟩,⟨⟨⟨Z247,Z3712,Z247,Z247⟩,⟨Z971,(R Z4977 u93 93),Z971,Z971⟩,⟨(R u7 Z1981 7),(R Z5564 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u99 Z2655 99),Z7284,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1187,(R (R Z5108 u84 84) u93 93),Z1187,Z1187⟩,⟨Z2177,Z5769,Z2177,Z2177⟩,⟨(R Z2902 u64 64),Z7553,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4364,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u31 Z1448 31),(R Z5230 u93 93),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R Z2319 u61 61),Z6732,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3103⟩,⟨⟨Z761,Z4615,Z761,Z761⟩,⟨(R u99 Z1793 99),Z5445,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2477 u64 64),(R Z6972 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z780 u12 12),Z4631,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 Z1802 99),Z5452,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2487,(R Z6982 u28 28),Z2487,Z2487⟩⟩,⟨⟨Z290,Z3722,Z290,Z290⟩,⟨(R (R Z994 u28 28) u52 52),Z4984,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R Z5572 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2661,Z7295,Z2661,Z2661⟩⟩,⟨⟨Z436,(R Z4067 u93 93),Z436,Z436⟩,⟨Z1200,(R Z5115 u84 84),Z1200,Z1200⟩,⟨(R Z2187 u122 122),Z5777,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2910,(R Z7589 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z609,(R Z4383 u93 93),Z609,Z609⟩,⟨(R u62 Z1510 62),Z5238,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2326,Z6773,Z2326,Z2326⟩,(R Z3118 u122 122)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3503,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z814 1),Z4703,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1845 99),Z5485,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u57 Z2515 57),Z7027,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3760,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨(R u38 Z2045 38),Z5612,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2718 u84 84),(R Z7356 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4163 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1233 u84 84),(R Z5149 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2230 99),Z5817,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2930,Z7678,Z2930,Z2930⟩⟩,⟨⟨Z657,(R Z4416 u93 93),Z657,Z657⟩,⟨Z1651,Z5272,Z1651,Z1651⟩,⟨(R u62 Z2360 62),(R Z6876 u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u26 26),Z4925,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1864,(R Z5515 u93 93),Z1864,Z1864⟩,⟨(R Z2586 u52 52),Z7064,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3827,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1115,Z5045,Z1115,Z1115⟩,⟨Z2083,Z5641,Z2083,Z2083⟩,⟨(R u62 Z2787 62),(R Z7434 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z525 76),Z4223,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5172 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2264 u12 12),Z5866,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z687,Z4459,Z687,Z687⟩,⟨(R u65 Z1703 65),Z5295,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2407 63),Z6900,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3335⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3672,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z940,Z4961,Z940,Z940⟩,⟨(R u38 Z1937 38),(R Z5546 u93 93),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2638 u35 35) u52 52),Z7183,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩⟩,⟨⟨Z386,Z3868,Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5089 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5754,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2852 117),Z7497,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z584 76),Z4340,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1393 u95 95),Z5215,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u76 Z2283 76),(R Z6493 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3048 121),(R Z7838 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4568,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z5429 u93 93),Z1752,Z1752⟩,⟨(R Z2451 u127 127),Z6933,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3454,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z790 76),Z4655,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5468,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2495,(R Z6993 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R Z297 u102 102),Z3733,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1028,Z4989,Z1028,Z1028⟩,⟨(R u71 Z2013 71),(R Z5584 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2697,(R Z7322 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4092,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1207,(R Z5120 u84 84),Z1207,Z1207⟩,⟨(R Z2210 u35 35),Z5790,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2914,(R Z7594 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z629,(R Z4391 u93 93),Z629,Z629⟩,⟨(R u31 Z1554 31),Z5242,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2336,(R Z6804 u52 52),Z2336,Z2336⟩,(R Z3123 u122 122)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z4904 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1849 99),Z5491,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7032 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3776,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1090,Z5024,Z1090,Z1090⟩,⟨Z2061,Z5618,Z2061,Z2061⟩,⟨(R u117 Z2757 117),(R (R Z7360 u28 28) u52 52),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z484,(R Z4172 u84 84),Z484,Z484⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5155 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2238,Z5823,Z2238,Z2238⟩,⟨(R u57 Z2940 57),(R Z7694 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z664,Z4429,Z664,Z664⟩,⟨(R (R Z1655 u94 94) u95 95),Z5278,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u62 Z2367 62),Z6886,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨Z87,Z3595,Z87,Z87⟩,⟨(R u90 Z907 90),Z4931,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u38 Z1876 38),(R Z5522 u93 93),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2599,Z7077,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z343 7),Z3831,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),(R (R Z5059 u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2093 57),Z5664,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7449 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R Z545 u67 67),Z4233,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1365 u28 28),(R Z5178 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2271,Z6057,Z2271,Z2271⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7761 u28 28) u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z699 u94 94),Z4475,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1714,Z5301,Z1714,Z1714⟩,⟨(R u63 Z2420 63),Z6912,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3679,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R Z4969 u93 93),Z958,Z958⟩,⟨(R u38 Z1945 38),(R Z5553 u93 93),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2644,(R Z7217 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5099 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,Z5759,Z2157,Z2157⟩,⟨(R u117 Z2864 117),(R Z7510 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z588 76),Z4347,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1426 76),(R Z5222 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2287 76),(R Z6565 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3069 u127 127),Z7847,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4584,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1759 u102 102),Z5435,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2459,Z6945,Z2459,Z2459⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z796 76),Z4675,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1818,Z5474,Z1818,Z1818⟩,⟨Z2501,(R Z6998 u28 28),Z2501,Z2501⟩⟩,⟨⟨(R u7 Z306 7),Z3739,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1049 u53 53),Z4996,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5591,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2704,Z7339,Z2704,Z2704⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4103,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1222,(R Z5125 u84 84),Z1222,Z1222⟩,⟨(R Z2215 u35 35),Z5797,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2922,(R Z7633 u28 28),Z2922,Z2922⟩⟩,⟨⟨Z647,(R Z4396 u93 93),Z647,Z647⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5249,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R Z2345 u125 125),(R Z6829 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z4911 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1853 99),Z5497,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2547 121),(R Z7036 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3783,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1100,Z5031,Z1100,Z1100⟩,⟨Z2075,Z5623,Z2075,Z2075⟩,⟨(R (R u117 Z2766 117) u125 125),Z7388,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z506,Z4195,Z506,Z506⟩,⟨(R u121 Z1277 121),(R Z5160 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z5835,Z2245,Z2245⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7725 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z675,Z4436,Z675,Z675⟩,⟨(R u1 Z1666 1),Z5283,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2384 126),Z6890,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3318⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨(R Z913 u84 84),(R Z4952 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1914 117),(R Z5526 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2608 u122 122),(R Z7132 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3858,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5064 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),Z5670,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2813 126),(R Z7481 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4315 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1376,(R Z5185 u84 84),Z1376,Z1376⟩,⟨(R u76 Z2275 76),Z6213,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7766 u28 28) u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z704 u94 94),Z4495,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u38 Z1724 38),(R Z5419 u93 93),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2431,Z6920,Z2431,Z2431⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3707,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4973 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u38 Z1949 38),(R Z5560 u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2648,(R (R Z7255 u28 28) u52 52),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z418 65),Z3880,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1177 u95 95),(R (R Z5105 u84 84) u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2164,Z5765,Z2164,Z2164⟩,⟨Z2888,(R Z7520 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z592 76),Z4359,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u90 Z1433 90),(R Z5227 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2310,Z6716,Z2310,Z2310⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4603,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1763 u102 102),Z5440,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2469,(R Z6961 u28 28),Z2469,Z2469⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z802 76),Z4687,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1836,Z5479,Z1836,Z1836⟩,⟨Z2505,Z7023,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z314 7),Z3754,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u93 93),Z5014,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2038,Z5608,Z2038,Z2038⟩,⟨(R Z2714 u84 84),(R Z7343 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4132 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1229 u84 84),(R Z5133 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2221,Z5804,Z2221,Z2221⟩,⟨Z2926,(R Z7648 u28 28),Z2926,Z2926⟩⟩,⟨⟨Z652,(R Z4404 u93 93),Z652,Z652⟩,⟨Z1606,Z5268,Z1606,Z1606⟩,⟨(R u62 Z2351 62),(R Z6844 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,(R Z4918 u84 84),Z859,Z859⟩,⟨Z1858,(R Z5511 u93 93),Z1858,Z1858⟩,⟨Z2560,Z7056,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z5039,Z1105,Z1105⟩,⟨(R Z2079 u102 102),Z5629,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7396,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4203,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5166 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2253,Z5850,Z2253,Z2253⟩,⟨(R u121 Z2961 121),(R Z7742 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z679,Z4441,Z679,Z679⟩,⟨(R u65 Z1695 65),Z5289,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2396 u102 102),Z6896,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3322⟩⟩,⟨⟨⟨Z164,Z3633,Z164,Z164⟩,⟨Z924,Z4957,Z924,Z924⟩,⟨(R u38 Z1928 38),(R Z5542 u93 93),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2613,Z7158,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z367 71),Z3862,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5068 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),Z5680,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z2833 63),Z7485,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z580 76),Z4324,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1389 u95 95),Z5210,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2279,Z6329,Z2279,Z2279⟩,⟨(R u57 Z3033 57),Z7809,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4561,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1736,(R Z5424 u93 93),Z1736,Z1736⟩,⟨Z2440,Z6928,Z2440,Z2440⟩,Z3378⟩⟩,⟨⟨⟨(R u38 Z265 38),Z3713,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z973,Z4979,Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z5566 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u99 Z2656 99),Z7287,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1191,(R (R Z5109 u84 84) u93 93),Z1191,Z1191⟩,⟨Z2180,Z5771,Z2180,Z2180⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7568 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4371 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u31 Z1461 31),(R Z5232 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2320 u61 61),Z6733,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3104⟩,⟨⟨Z762,Z4616,Z762,Z762⟩,⟨(R u99 Z1794 99),Z5446,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2478 u64 64),Z6974,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37962 ok37962)
