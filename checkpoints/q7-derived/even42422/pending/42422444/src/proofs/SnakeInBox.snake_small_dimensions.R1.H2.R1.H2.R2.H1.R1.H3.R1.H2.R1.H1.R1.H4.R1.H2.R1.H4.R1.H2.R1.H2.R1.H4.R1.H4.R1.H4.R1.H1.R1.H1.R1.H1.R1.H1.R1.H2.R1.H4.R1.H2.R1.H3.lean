import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s25955 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83569326784536) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1035927976699068470) (lf 1417261) (lf 1417261)) (node (lf 53332287348809) (lf 8560262102494514708488) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 7969885249331675054128) (lf 3162391) (lf 3162391))) (node (node (lf 1155085) (lf 126450682920988) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 1026926274868412480) (lf 105015777091735) (lf 105015777091735)) (node (lf 127558718603460) (lf 8781695091172493295628) (lf 127558718603460) (lf 127558718603460)) (lf 3342673)) (node (node (lf 18143619768341) (lf 13422510152) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389105) (lf 125351037239382) (lf 106115691389105) (lf 106115691389105)) (node (lf 1071985919098699946) (lf 855785094336987158) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 837753102903230488)) (node (node (lf 1318945) (lf 1144008871808548908) (lf 1318945) (lf 1318945)) (node (lf 7047028745) (lf 5682272789415183171592) (lf 7047028745) (lf 7047028745)) (node (lf 8523800631) (lf 8191327234213792120864) (lf 8523800631) (lf 8523800631)) (lf 109960491696200))) (node (node (node (lf 1597579) (lf 1026904284635856920) (lf 1597579) (lf 1597579)) (node (lf 96768634421388) (lf 9371972910223507357750) (lf 96768634421388) (lf 96768634421388)) (node (lf 136903761928345) (lf 8191020978444014092300) (lf 136903761928345) (lf 136903761928345)) (node (lf 3178785) (lf 1044943977549987910) (lf 3178785) (lf 3178785))) (node (node (lf 1695879) (lf 109962706092076) (lf 1695879) (lf 1695879)) (node (lf 106115288719513) (lf 1026930672914841672) (lf 106115288719513) (lf 106115288719513)) (node (lf 131407277777095) (lf 6051252713483388846100) (lf 131407277777095) (lf 131407277777095)) (lf 3342687)) (node (node (lf 101715631349911) (lf 15301640278) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235326147) (lf 1053968763756265562) (lf 15235326147) (lf 15235326147)) (node (lf 1040495) (lf 7969903249436533407766) (lf 1040495) (lf 1040495)) (lf 9328869404)) (node (node (lf 864779649745617040) (lf 105558217064500) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663051) (lf 7305604282303086018568) (lf 1663051) (lf 1663051)) (node (lf 136905775456441) (lf 8560081973902582349860) (lf 136905775456441) (lf 136905775456441)) (lf 139647305891936))) (node (node (node (lf 10000343173) (lf 704540) (lf 10000343173) (lf 10000343173)) (node (lf 105564995944592) (lf 102261024456762) (lf 105564995944592) (lf 105564995944592)) (node (lf 17047478430) (lf 7969687071156861091852) (lf 17047478430) (lf 17047478430)) (node (lf 3522871) (lf 8781623061066245931070) (lf 3522871) (lf 3522871))) (node (node (lf 10403094675) (lf 15435874356) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454634) (lf 9372062992111659581512) (lf 104466155454634) (lf 104466155454634)) (node (lf 1908841) (lf 7305703368091958116372) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 126459138850916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15369543813) (lf 9372063010803357253738) (lf 15369543813) (lf 15369543813)) (node (lf 893033) (lf 828753601236353050) (lf 893033) (lf 893033)) (lf 1138784)) (node (node (lf 55528894341157) (lf 126450683002932) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972619) (lf 7453232278088559411208) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902398014) (lf 999900283486847014) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 109961363914776))) (node (node (node (lf 1188989885655097348) (lf 100061598367772) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1387172460461703204) (lf 900825483691229248) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15369789603) (lf 7010528436916257636364) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 8781695125257353756746) (lf 3342661) (lf 3342661))) (node (node (lf 83572884127876) (lf 12482871354) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117047) (lf 139646433230924) (lf 140200686117047) (lf 140200686117047)) (node (lf 136355080093896) (lf 6493974572352735019030) (lf 136355080093896) (lf 136355080093896)) (lf 3416479)) (node (node (lf 15944730714125) (lf 9371783753541599313964) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 999903578733396030) (lf 4899528773) (lf 4899528773)) (node (lf 2023635) (lf 7010555469509138186272) (lf 2023635) (lf 2023635)) (lf 100064886882358)) (node (node (lf 1035927981061849222) (lf 7379562420672666271798) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564352197) (lf 999900281473581064) (lf 14564352197) (lf 14564352197)) (node (lf 3482023) (lf 7010555475006696325162) (lf 3482023) (lf 3482023)) (lf 7379517368183718068248)))) (node (node (node (node (lf 548899) (lf 1116976278525280280) (lf 548899) (lf 548899)) (node (lf 59926403964965) (lf 1026920777310191670) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106505241) (lf 5682263784414951669772) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326231) (lf 891817192172601406) (lf 3326231) (lf 3326231))) (node (node (lf 1207006484530044932) (lf 125351037157404) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015642841255) (lf 9371972915721065496640) (lf 105015642841255) (lf 105015642841255)) (node (lf 127558718357668) (lf 828744804740546580) (lf 127558718357668) (lf 127558718357668)) (lf 3490135)) (node (node (lf 48930482233367) (lf 128656283091016) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115624272048) (lf 139646433230934) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315742765) (lf 1071957876451164182) (lf 7315742765) (lf 7315742765)) (lf 83572212580376)) (node (node (lf 53330676293657) (lf 9371999926323713490988) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107668906183) (lf 6272568599774962565128) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114800375) (lf 8781695102167609573408) (lf 17114800375) (lf 17114800375)) (lf 128652189450316))) (node (node (node (lf 7158066364012550996100) (lf 1143997876692320280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 909361) (lf 864793388137316410) (lf 909361) (lf 909361)) (node (lf 12765696389844703002650) (lf 7231799293808627335180) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195173) (lf 1044953873154637912) (lf 3195173) (lf 3195173))) (node (node (lf 10805715085) (lf 125355869110316) (lf 10805715085) (lf 10805715085)) (node (lf 105565532897432) (lf 109957605965896) (lf 105565532897432) (lf 105565532897432)) (node (lf 131407143526599) (lf 828750302298767380) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 119309428007063) (lf 17046683734) (lf 119309428007063) (lf 119309428007063)) (node (lf 14161633475) (lf 1035953265466703968) (lf 14161633475) (lf 14161633475)) (node (lf 131407411994831) (lf 6051252716781923729434) (lf 131407411994831) (lf 131407411994831)) (lf 139647305891868)) (node (node (lf 11208532131) (lf 109957203165236) (lf 11208532131) (lf 11208532131)) (node (lf 1486246157188956235) (lf 828750301493461000) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905708208312) (lf 8191327236412815376420) (lf 136905708208312) (lf 136905708208312)) (lf 1053968765970890854))) (node (node (node (lf 11074117765) (lf 15704342556) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 1144016568389828666) (lf 1466419) (lf 1466419)) (node (lf 53332690018337) (lf 6493974566855176880140) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 8191327254005001420868) (lf 3522875) (lf 3522875))) (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 128649974693964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274569) (lf 999900282278887444) (lf 7047274569) (lf 7047274569)) (lf 3252619)) (node (node (lf 7969822190145161560200) (lf 128658296356966) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1468220762355195970) (lf 720652914447876108) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1657385143260479536) (lf 999900282681540634) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 16644137080)) (node (node (lf 125905692565667) (lf 125351037239348) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 828755799051681800) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 7453340380972290916390) (lf 140203773386943) (lf 140203773386943)) (lf 125354526933016))) (node (node (node (lf 84122371432581) (lf 900822184887795740) (lf 84122371432581) (lf 84122371432581)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 15772442819) (lf 7969786150348663422988) (lf 15772442819) (lf 15772442819)) (lf 3260743)) (node (node (lf 1252047977019793426) (lf 125356808634426) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 140200551833759) (lf 1144039658134208588) (lf 140200551833759) (lf 140200551833759)) (node (lf 61030076604459) (lf 6493992586751244533782) (lf 61030076604459) (lf 61030076604459)) (lf 3539325)) (node (node (lf 1279039888305635340) (lf 94563771973676) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5973286983) (lf 5682227753418909384712) (lf 5973286983) (lf 5973286983)) (node (lf 1728691) (lf 882806692772347936) (lf 1728691) (lf 1728691)) (lf 1026920779927552054)) (node (node (lf 3959791659) (lf 8412580088802280210486) (lf 3959791659) (lf 3959791659)) (node (lf 1777813) (lf 8781505937789120135176) (lf 1777813) (lf 1777813)) (node (lf 3211529) (lf 999900283755282474) (lf 3211529) (lf 3211529)) (lf 8412535036313332006936)))) (node (node (node (node (lf 1335429) (lf 1026904284635775000) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 1026920777310224438) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769369) (lf 6272559594774731063308) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195163) (lf 891820490707484740) (lf 3195163) (lf 3195163))) (node (node (lf 94567664820362) (lf 139646433181724) (lf 94567664820362) (lf 94567664820362)) (node (lf 135802505322647) (lf 109957605851208) (lf 135802505322647) (lf 135802505322647)) (node (lf 57731273252903) (lf 6051225691885624573972) (lf 57731273252903) (lf 57731273252903)) (lf 3342681)) (node (node (lf 48929945329673) (lf 786508) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115221553312) (lf 1144040757645852758) (lf 106115221553312) (lf 106115221553312)) (node (lf 7315693645) (lf 8781505945485701529622) (lf 7315693645) (lf 7315693645)) (lf 1138716)) (node (node (lf 1297089473536073752) (lf 1035927976698888244) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 119310502109321) (lf 7453160220494521352200) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114783927) (lf 7453250307880231714852) (lf 17114783927) (lf 17114783927)) (lf 125353654517846))) (node (node (node (lf 2483101701) (lf 9372062965723380514840) (lf 2483101701) (lf 2483101701)) (node (lf 516135) (lf 8486367067296275890234) (lf 516135) (lf 516135)) (node (lf 69825498701915) (lf 8781325796003048243212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 1071984267011932264) (lf 3375413) (lf 3375413))) (node (node (lf 11879587985) (lf 12482723892) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 1035937872303882312) (lf 1531963) (lf 1531963)) (node (lf 135805726941351) (lf 8191075026037589147668) (lf 135805726941351) (lf 135805726941351)) (lf 3457381)) (node (node (lf 101715094446217) (lf 15704342618) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505150531) (lf 1144040757645852768) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407344877774) (lf 828750302701420570) (lf 131407344877774) (lf 131407344877774)) (lf 12483387450)) (node (node (lf 11476983971) (lf 6443073588) (lf 11476983971) (lf 11476983971)) (node (lf 128656686538890) (lf 7010501413119470108680) (lf 128656686538890) (lf 128656686538890)) (node (lf 1007723) (lf 828759099599880230) (lf 1007723) (lf 1007723)) (lf 10200776728))) (node (node (node (lf 13221798021) (lf 109955995041820) (lf 13221798021) (lf 13221798021)) (node (lf 3959873587) (lf 1144016568389910586) (lf 3959873587) (lf 3959873587)) (node (lf 1859683) (lf 7969714092754625363980) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 8781560015069509140550) (lf 3440961) (lf 3440961))) (node (node (lf 7748434236364146507923) (lf 12214517814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 125351037190220) (lf 4362592311) (lf 4362592311)) (node (lf 66527500738633) (lf 8781532965983954173972) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 1270064574820999186) (lf 94563100688428) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1468229559387742274) (lf 792723702222815268) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 974899) (lf 7231862355198526914592) (lf 974899) (lf 974899)) (lf 94567328743468)) (node (node (lf 1026915284114751620) (lf 7379535399074901999670) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 794697) (lf 8191120055436793167880) (lf 794697) (lf 794697)) (node (lf 140203706269886) (lf 7453376409769309945894) (lf 140203706269886) (lf 140203706269886)) (lf 774702703892070424))) (node (node (node (lf 7379382255801213173892) (lf 1144019866924613660) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 65424633159703) (lf 1053947873035124800) (lf 65424633159703) (lf 65424633159703)) (node (lf 57731139018789) (lf 999900281742016524) (lf 57731139018789) (lf 57731139018789)) (lf 3195211)) (node (node (lf 100615582834835) (lf 12885524544) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019871287656606) (lf 1144042956669141068) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 131407411962059) (lf 7969741119849947774998) (lf 131407411962059) (lf 131407411962059)) (lf 3441023)) (node (node (lf 12819112095) (lf 1035922479140929580) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964745) (lf 6493884492663606050824) (lf 48933166964745) (lf 48933166964745)) (node (lf 958517) (lf 1044936279357980704) (lf 958517) (lf 958517)) (lf 900822189384204346)) (node (node (lf 102815948431523) (lf 900819987475267638) (lf 102815948431523) (lf 102815948431523)) (node (lf 48934106587207) (lf 8560172030501967134728) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178765) (lf 8191264189316566958122) (lf 3178765) (lf 3178765)) (lf 900803493458673688)))) (node (node (node (node (lf 1335431) (lf 1143997876692238360) (lf 1335431) (lf 1335431)) (node (lf 96768634470564) (lf 1035927976699232310) (lf 96768634470564) (lf 96768634470564)) (node (lf 12691900407449987383320) (lf 7231790286609372577804) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3391773) (lf 1044942878038360132) (lf 3391773) (lf 3391773))) (node (node (lf 1695889) (lf 11543150636) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 1117002666804346952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407277777123) (lf 7010456383720266088468) (lf 131407277777123) (lf 131407277777123)) (lf 3473755)) (node (node (lf 84122774184073) (lf 16643981388) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 126450683084890) (lf 5033746499) (lf 5033746499)) (node (lf 7449960551) (lf 8781532967083465801750) (lf 7449960551) (lf 7449960551)) (lf 102263909990428)) (node (node (lf 864779649745617040) (lf 102260353220660) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 972888033719779464) (lf 6051225685288554807304) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13872496543863466164312) (lf 7305703376888051138596) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 128652189450330))) (node (node (node (lf 4630618117) (lf 12482723868) (lf 4630618117) (lf 4630618117)) (node (lf 4362477613) (lf 8486403096093294919738) (lf 4362477613) (lf 4362477613)) (node (lf 1576329145255452758) (lf 6493947545257412608012) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3506485) (lf 8191246185913173721150) (lf 3506485) (lf 3506485))) (node (node (lf 1812111379) (lf 704564) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 9150611991234194735176) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8781695141208057757862) (lf 7453232284685629177876) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457387)) (node (node (lf 119307817394313) (lf 15435874400) (lf 119307817394313) (lf 119307817394313)) (node (lf 13490495683) (lf 8634112179761805312100) (lf 13490495683) (lf 13490495683)) (node (lf 909421) (lf 6272631660065350516762) (lf 909421) (lf 909421)) (lf 1138764)) (node (node (lf 15235113123) (lf 139646433067060) (lf 15235113123) (lf 15235113123)) (node (lf 5167996941) (lf 828753600028393480) (lf 5167996941) (lf 5167996941)) (node (lf 208915397509228) (lf 882806693175001126) (lf 208915397509228) (lf 208915397509228)) (lf 10200973336))) (node (node (node (lf 1368199) (lf 837769590141796380) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 1144016568389992506) (lf 12550824099) (lf 12550824099)) (node (lf 7181492323) (lf 7453223273088327909388) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 8560289158177139441734) (lf 3178821) (lf 3178821))) (node (node (lf 83417800140907063963435012) (lf 128655075131446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523341879) (lf 125351037239372) (lf 8523341879) (lf 8523341879)) (node (lf 136904835915977) (lf 8560262109091584475156) (lf 136904835915977) (lf 136904835915977)) (lf 3187075)) (node (node (lf 102265185853578) (lf 8633895976193365557292) (lf 102265185853578) (lf 102265185853578)) (node (lf 1035937878814244998) (lf 909818392448942118) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811059) (lf 828753601639006240) (lf 811059) (lf 811059)) (lf 1116987274916986924)) (node (node (lf 1324114369164140578) (lf 837769592691966006) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5839151171) (lf 882806691161735176) (lf 5839151171) (lf 5839151171)) (node (lf 3227907) (lf 8781559997477323096102) (lf 3227907) (lf 3227907)) (lf 900803493190074392))) (node (node (node (lf 1155211) (lf 1026930672914726940) (lf 1155211) (lf 1155211)) (node (lf 105015777091763) (lf 1116998268757917760) (lf 105015777091763) (lf 105015777091763)) (node (lf 128108474425541) (lf 8560181039900245147660) (lf 128108474425541) (lf 128108474425541)) (lf 3178833)) (node (node (lf 819738705199775878) (lf 126456722931776) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1441187619047604256) (lf 126450683035734) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130857656139978) (lf 7231916392896497319958) (lf 130857656139978) (lf 130857656139978)) (lf 83572212072472)) (node (node (lf 14966579355) (lf 1026915279752052780) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 5682263782215928414216) (lf 4899512329) (lf 4899512329)) (node (lf 8121147479) (lf 8560181050895361425440) (lf 8121147479) (lf 8121147479)) (lf 1035933476740448320)) (node (node (lf 837764100167843978) (lf 100061330112566) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232641372183) (lf 8560181037701221892104) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 1071957878195994672) (lf 3326221) (lf 3326221)) (lf 8412616101106624823320))))) (node (node (node (node (node (lf 286725) (lf 1026904284635693080) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 1053942375476985910) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769431) (lf 8560289124092278980616) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 8191327243009885143088) (lf 3211543) (lf 3211543))) (node (node (lf 42334217805837) (lf 128649974611996) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505339063) (lf 1035933474257371200) (lf 135802505339063) (lf 135802505339063)) (node (lf 127558718603428) (lf 5682272796012252938260) (lf 127558718603428) (lf 127558718603428)) (lf 3359063)) (node (node (lf 13745439023113) (lf 13422559304) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389089) (lf 126450683084886) (lf 106115691389089) (lf 106115691389089)) (node (lf 893035) (lf 972878684648833046) (lf 893035) (lf 893035)) (lf 900803497686532120)) (node (node (lf 35736342732825) (lf 1053936877919010860) (lf 35736342732825) (lf 35736342732825)) (node (lf 119310502125765) (lf 5903633718300100444168) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798679) (lf 8560262115688654241824) (lf 7986798679) (lf 7986798679)) (lf 1053952273296474184))) (node (node (node (lf 1335443) (lf 1035911484024815640) (lf 1335443) (lf 1335443)) (node (lf 401451) (lf 9371981917422762115126) (lf 401451) (lf 401451)) (node (lf 136354006106264) (lf 8559955859918876213260) (lf 136354006106264) (lf 136354006106264)) (node (lf 3211553) (lf 1071965575314260038) (lf 3211553) (lf 3211553))) (node (node (lf 1695903) (lf 11543347244) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 1053952271081717832) (lf 136902151184567) (lf 136902151184567)) (node (lf 131407277777063) (lf 6125039689778361270292) (lf 131407277777063) (lf 131407277777063)) (lf 3408225)) (node (node (lf 119307817394327) (lf 15435874390) (lf 119307817394327) (lf 119307817394327)) (node (lf 13624729795) (lf 1144040757645852762) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324327) (lf 8781559988681230073878) (lf 69826438324327) (lf 69826438324327)) (lf 9328918556)) (node (node (lf 105563922038928) (lf 1026926274868150324) (lf 105563922038928) (lf 105563922038928)) (node (lf 58829979623499) (lf 8781343808202534502408) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835801273) (lf 8781442902787499622436) (lf 136904835801273) (lf 136904835801273)) (lf 1035953267949748324))) (node (node (node (lf 11074084997) (lf 737308) (lf 11074084997) (lf 11074084997)) (node (lf 12886352044) (lf 1026922976333365306) (lf 12886352044) (lf 12886352044)) (node (lf 139652943691934) (lf 6051252709085342334988) (lf 139652943691934) (lf 139652943691934)) (node (lf 3359035) (lf 8781695118660283990078) (lf 3359035) (lf 3359035))) (node (node (lf 12013707411) (lf 15704342580) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454618) (lf 6443155532) (lf 104466155454618) (lf 104466155454618)) (node (lf 7047274597) (lf 7969786154746709934100) (lf 7047274597) (lf 7047274597)) (lf 3359091)) (node (node (lf 7969822190145161576596) (lf 128658162139236) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1026930679425286276) (lf 666609718516678668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726385) (lf 7453232287984164061210) (lf 7315726385) (lf 7315726385)) (lf 15301959780)) (node (node (lf 55528894275589) (lf 139646433148980) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040714443) (lf 8191102041038283653128) (lf 16040714443) (lf 16040714443)) (node (lf 140204310388959) (lf 1044936279760633894) (lf 140204310388959) (lf 140204310388959)) (lf 10201169944))) (node (node (node (lf 145140366778372) (lf 1053942375476805660) (lf 145140366778372) (lf 145140366778372)) (node (lf 1387172460461703188) (lf 900825484362317888) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15772475619) (lf 7453250294686092181516) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 8560289168072744091736) (lf 3162439) (lf 3162439))) (node (node (lf 1237015) (lf 12482953274) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 1035953265466703948) (lf 140200686117023) (lf 140200686117023)) (node (lf 136355080077512) (lf 828750302432985110) (lf 136355080077512) (lf 136355080077512)) (lf 3441021)) (node (node (lf 18143888187405) (lf 900814488574951468) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 1071978764957499486) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 7231916398394055458848) (lf 2023603) (lf 2023603)) (lf 100064886964278)) (node (node (lf 126456052375686) (lf 864791189114060854) (lf 126456052375686) (lf 126456052375686)) (node (lf 1728709) (lf 1044936277747367944) (lf 1728709) (lf 1728709)) (node (lf 3547567) (lf 7453277332776530870314) (lf 3547567) (lf 3547567)) (lf 819738700165857304)))) (node (node (node (node (lf 1161964990027153412) (lf 1143997876692156440) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 59926403964941) (lf 1053942375477067830) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882073) (lf 5903624713299868942348) (lf 66526426882073) (lf 66526426882073)) (node (lf 3408153) (lf 999903583229689918) (lf 3408153) (lf 3408153))) (node (node (lf 1207006484530167821) (lf 126450683002908) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 105015642841239) (lf 9371981922920320254016) (lf 105015642841239) (lf 105015642841239)) (node (lf 1892455) (lf 7010438369321756573716) (lf 1892455) (lf 1892455)) (lf 3539287)) (node (node (lf 48929945346057) (lf 136352864600136) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115624272032) (lf 1035953265466703958) (lf 106115624272032) (lf 106115624272032)) (node (lf 893029) (lf 7305766419586253045782) (lf 893029) (lf 893029)) (lf 83572212629528)) (node (node (lf 1297071879269613592) (lf 900819985864507444) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 119310502125705) (lf 6493929528659879837704) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712130791) (lf 828753601907441700) (lf 16712130791) (lf 16712130791)) (lf 136348770959436))) (node (node (node (lf 1089541) (lf 8486529178191163850776) (lf 1089541) (lf 1089541)) (node (lf 352295) (lf 864793388808405050) (lf 352295) (lf 352295)) (node (lf 12765696388194831515674) (lf 7305586270103599759372) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162407) (lf 1071975470918910040) (lf 3162407) (lf 3162407))) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 1026930672914874440) (lf 136352328261814) (lf 136352328261814)) (node (lf 131407143526567) (lf 7010483405318030360596) (lf 131407143526567) (lf 131407143526567)) (lf 3375461)) (node (node (lf 88520954912905) (lf 786522) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235375299) (lf 1053967664244621408) (lf 15235375299) (lf 15235375299)) (node (lf 140203773485263) (lf 6125039693076896153626) (lf 140203773485263) (lf 140203773485263)) (lf 11543863340)) (node (node (lf 11476967587) (lf 109957605818420) (lf 11476967587) (lf 11476967587)) (node (lf 1486246157188948034) (lf 7969714090555602108424) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1121531562716496056) (lf 8560289139485441769508) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1117019160754192486))) (node (node (node (lf 13221601413) (lf 17046683676) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 102261024538682) (lf 3691421747) (lf 3691421747)) (node (lf 6510338081) (lf 828750301761896460) (lf 6510338081) (lf 6510338081)) (node (lf 3350935) (lf 8560262135479863541828) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 105565330604086) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 136347495612492) (lf 1564735) (lf 1564735)) (node (lf 66527500755017) (lf 1044936278552674324) (lf 66527500755017) (lf 66527500755017)) (lf 3375481)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (node (lf 1468229558448218178) (lf 972859991139221526) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1007735) (lf 1044936278955327514) (lf 1007735) (lf 1007735)) (lf 17046790270)) (node (node (lf 125905692565637) (lf 139646433230900) (lf 125905692565637) (lf 125905692565637)) (node (lf 6510190665) (lf 7010528434717234380808) (lf 6510190665) (lf 6510190665)) (node (lf 140204243271902) (lf 8560145025396877279270) (lf 140204243271902) (lf 140204243271902)) (lf 126454038577176))) (node (node (node (lf 110511187370117) (lf 102259682131996) (lf 110511187370117) (lf 110511187370117)) (node (lf 34638307680295) (lf 9371846814931498893376) (lf 34638307680295) (lf 34638307680295)) (node (lf 15772442787) (lf 882806691430170636) (lf 15772442787) (lf 15772442787)) (lf 3293511)) (node (node (lf 1252047979033067543) (lf 126456320278586) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 864796144299327646) (lf 1053968763756265548) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 109412288176133265261609034) (lf 7969732112650693017622) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359103)) (node (node (lf 1279039888305586188) (lf 94564040409132) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7047028807) (lf 5903588682303826657288) (lf 7047028807) (lf 7047028807)) (node (lf 135255098540210) (lf 891813892027105312) (lf 135255098540210) (lf 135255098540210)) (lf 1035927979182309430)) (node (node (lf 58827831877675) (lf 8486367065097252634678) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564237461) (lf 7305793433487435923464) (lf 14564237461) (lf 14564237461)) (node (lf 3227913) (lf 1044936280029069354) (lf 3227913) (lf 3227913)) (lf 7379535382582227583000)))) (node (node (node (node (lf 1597573) (lf 1035911484024733720) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 1053942375477100598) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426767385) (lf 6493920523659648335884) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244315) (lf 909834889216999492) (lf 3244315) (lf 3244315))) (node (node (lf 94567463469188) (lf 126450683084828) (lf 94567463469188) (lf 94567463469188)) (node (lf 135801968320663) (lf 1026930672914759752) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029808136231) (lf 6125012668180596998164) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 48930482233353) (lf 15301640268) (lf 48930482233353) (lf 48930482233353)) (node (lf 1597507) (lf 1144042956669141078) (lf 1597507) (lf 1597507)) (node (lf 7315693613) (lf 7305793441184017317910) (lf 7315693613) (lf 7315693613)) (lf 94567328481308)) (node (node (lf 10625756967207516209176) (lf 1144014369366392884) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 128106595131529) (lf 7969669054559328321544) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781943) (lf 828759099465662500) (lf 16577781943) (lf 16577781943)) (lf 128652189450326))) (node (node (node (lf 4630585349) (lf 11543085084) (lf 4630585349) (lf 4630585349)) (node (lf 909351) (lf 900822185156345914) (lf 909351) (lf 909351)) (node (lf 69825498701911) (lf 6051225687487578062860) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 7305793463174249873470) (lf 3391797) (lf 3391797))) (node (node (lf 792721505079361672) (lf 12885426228) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638576050203) (lf 1053952271081799752) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143297191) (lf 8781370836397368541204) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)) (node (node (lf 119307280490633) (lf 16643981402) (lf 119307280490633) (lf 119307280490633)) (node (lf 11953832472922519257092) (lf 1117021358502264928) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 139654017663182) (lf 7010483408616565243930) (lf 139654017663182) (lf 139654017663182)) (lf 12886040640)) (node (node (lf 12013854883) (lf 125351037075508) (lf 12013854883) (lf 12013854883)) (node (lf 128656485138570) (lf 7305649318299359805448) (lf 128656485138570) (lf 128656485138570)) (node (lf 1007707) (lf 7305703377987562766374) (lf 1007707) (lf 1007707)) (lf 900803493189877784))) (node (node (node (lf 7231862348606289805445) (lf 5100699676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550856883) (lf 102261024571450) (lf 12550856883) (lf 12550856883)) (node (lf 6913040483) (lf 6493992581253686394892) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 8191327255104513048646) (lf 3506497) (lf 3506497))) (node (node (lf 1220629) (lf 12214599734) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 128649974726732) (lf 69823350956087) (lf 69823350956087)) (node (lf 8121032777) (lf 7969885233938512265236) (lf 8121032777) (lf 8121032777)) (lf 3473785)) (node (node (lf 1270064576834273307) (lf 1053936877918650412) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 127007486189767) (lf 101166076616740) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007715) (lf 7453223284083444187168) (lf 1007715) (lf 1007715)) (lf 94567328858156)) (node (node (lf 125355399856260) (lf 837769591349788726) (lf 125355399856260) (lf 125355399856260)) (node (lf 184724396539976) (lf 828759097586614280) (lf 184724396539976) (lf 184724396539976)) (node (lf 1148553160883421374) (lf 8191246172719034187814) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 774702705234247704))) (node (node (node (lf 900799099506311300) (lf 109956263641116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512784544503578662) (lf 105559559422016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 107598678076773038304280644) (lf 1044936278015803404) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244363)) (node (node (lf 100615985504407) (lf 12885606464) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019321196298398) (lf 1144050653250650188) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 131407411962027) (lf 7453250300183650320406) (lf 131407411962027) (lf 131407411962027)) (lf 3473791)) (node (node (lf 14966595743) (lf 1053936877918847020) (lf 14966595743) (lf 14966595743)) (node (lf 57729259986953) (lf 7010393326728413020168) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023543) (lf 7969849211738563002400) (lf 2023543) (lf 2023543)) (lf 102263910137914)) (node (node (lf 129204227498147) (lf 8412616117599299239990) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775721031) (lf 7453376393276635529224) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 8781559999676346351658) (lf 3195149) (lf 3195149)) (lf 900803494129762328)))) (node (node (node (node (lf 1597575) (lf 83569326899224) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 1053942375477149750) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711885001) (lf 7305577262904345001996) (lf 16711885001) (lf 16711885001)) (node (lf 3440925) (lf 1071964475802632260) (lf 3440925) (lf 3440925))) (node (node (lf 1302667) (lf 100067101294636) (lf 1302667) (lf 1302667)) (node (lf 9076626847213796245654) (lf 1144024264971223112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108608643271) (lf 7305604288900155785236) (lf 128108608643271) (lf 128108608643271)) (lf 3490139)) (node (node (lf 101715094462613) (lf 17046683724) (lf 101715094462613) (lf 101715094462613)) (node (lf 13356277955) (lf 128649974775898) (lf 13356277955) (lf 13356277955)) (node (lf 8523735147) (lf 7453376400973216923670) (lf 8523735147) (lf 8523735147)) (lf 109960491499548)) (node (node (lf 88521290481808) (lf 102260621656116) (lf 88521290481808) (lf 88521290481808)) (node (lf 1044945627757707400) (lf 6125012661583527231496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1693419988264583272) (lf 7453277329477995986980) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 136348770959450))) (node (node (node (lf 4630683653) (lf 12885426204) (lf 4630683653) (lf 4630683653)) (node (lf 532529) (lf 9371846811632964010042) (lf 532529) (lf 532529)) (node (lf 1576329145188302934) (lf 828747003226963980) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3522869) (lf 8560181067388035842110) (lf 3522869) (lf 3522869))) (node (node (lf 1812127763) (lf 737332) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 9371981927318366765128) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076843046387410583718) (lf 7453250299084138692628) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3285391)) (node (node (lf 119309428072601) (lf 15704342624) (lf 119309428072601) (lf 119309428072601)) (node (lf 15369543875) (lf 9371981942711529554020) (lf 15369543875) (lf 15369543875)) (node (lf 909417) (lf 6493992588950267789338) (lf 909417) (lf 909417)) (lf 1138774)) (node (node (lf 8338730055520019054755) (lf 6040502324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 7010510420318724866056) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089087) (lf 891813892429758502) (lf 2089087) (lf 2089087)) (lf 100065759117336))) (node (node (node (lf 1630343) (lf 864791188308672540) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 9371972912422530613306) (lf 12550824083) (lf 12550824083)) (node (lf 15504023779) (lf 828753600296828940) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 8781650087062056714310) (lf 3195205) (lf 3195205))) (node (node (lf 10182728842672787832836) (lf 139650191573046) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115691405495) (lf 126450683084876) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904835899593) (lf 828747003898052630) (lf 136904835899593) (lf 136904835899593)) (lf 3219847)) (node (node (lf 837756402512576650) (lf 837764093791649836) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1035941177416278150) (lf 909820591069544490) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 679987) (lf 7453232291282698944544) (lf 679987) (lf 679987)) (lf 100064886702132)) (node (node (lf 127005875298467) (lf 8412553067204515938358) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728707) (lf 891813890416492552) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 8560262118987189125158) (lf 3260675) (lf 3260675)) (lf 83568655499288))) (node (node (node (lf 1269899) (lf 1117002666804314140) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 1144019866924793920) (lf 101717107957927) (lf 101717107957927)) (node (lf 128108474425509) (lf 8781541968785162420236) (lf 128108474425509) (lf 128108474425509)) (lf 3211601)) (node (node (lf 819742003801809030) (lf 139650862661696) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 175926223028272) (lf 128649974726742) (lf 175926223028272) (lf 175926223028272)) (node (lf 130857656139946) (lf 7305703369191469744150) (lf 130857656139946) (lf 130857656139946)) (lf 10201686040)) (node (node (lf 12819095703) (lf 1035922479141011500) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 5903624711100845686792) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147447) (lf 8781541979780278698016) (lf 8121147447) (lf 8121147447)) (lf 1116998270033264704)) (node (node (lf 1053936882281627786) (lf 100061598548022) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 103367511432038939215151174) (lf 8781541966586139164680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 7305766433879904206896) (lf 3195157) (lf 3195157)) (lf 9150485864056349065240))))) (node (node (node (node (node (lf 548869) (lf 1035911484024651800) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 1144014369366573110) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348761) (lf 8781650052977196253192) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 8560262124484747264048) (lf 3227927) (lf 3227927))) (node (node (lf 1206988891270258692) (lf 139646433067036) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 101717107859607) (lf 1116998268757999680) (lf 101717107859607) (lf 101717107859607)) (node (lf 1044961022799544484) (lf 5903633724897170210836) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408215)) (node (node (lf 48929945346069) (lf 125357748158536) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691323553) (lf 128649974775894) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315742821) (lf 999900282413105174) (lf 7315742821) (lf 7315742821)) (lf 83572212465688)) (node (node (lf 53328528777241) (lf 1144008871808598060) (lf 53328528777241) (lf 53328528777241)) (node (lf 128106595147973) (lf 6051207670890045292552) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798647) (lf 8781623044573571514400) (lf 7986798647) (lf 7986798647)) (lf 9328869452))) (node (node (node (lf 1597587) (lf 1053925882802733080) (lf 1597587) (lf 1597587)) (node (lf 401447) (lf 9371999931821271629878) (lf 401447) (lf 401447)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 1044946176573243466) (lf 3244321) (lf 3244321))) (node (node (lf 927828394321723526) (lf 11543429164) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 136901614297241) (lf 1117002666804428872) (lf 136901614297241) (lf 136901614297241)) (node (lf 135805324288199) (lf 6272613642368306118676) (lf 135805324288199) (lf 135805324288199)) (lf 3440993)) (node (node (lf 101715094462601) (lf 15704342614) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161600707) (lf 1144042956669141082) (lf 14161600707) (lf 14161600707)) (node (lf 7449960551) (lf 8191327228716233981974) (lf 7449960551) (lf 7449960551)) (lf 125353654517788)) (node (node (lf 1335331) (lf 109956263641140) (lf 1335331) (lf 1335331)) (node (lf 1486237360156401730) (lf 6051252706886319079432) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 136905708339416) (lf 999900283352629284) (lf 136905708339416) (lf 136905708339416)) (lf 1053967666459263076))) (node (node (node (lf 13221568645) (lf 786460) (lf 13221568645) (lf 13221568645)) (node (lf 11879678096) (lf 1035930175722324026) (lf 11879678096) (lf 11879678096)) (node (lf 139652943691934) (lf 6125039685380314759180) (lf 139652943691934) (lf 139652943691934)) (node (lf 3391803) (lf 7969885260326791331908) (lf 3391803) (lf 3391803))) (node (node (lf 14161191059) (lf 16643981364) (lf 14161191059) (lf 14161191059)) (node (lf 104466155389082) (lf 125351037157452) (lf 104466155389082) (lf 104466155389082)) (node (lf 66527500755045) (lf 855785094202769428) (lf 66527500755045) (lf 66527500755045)) (lf 3391859)) (node (node (lf 7969822186296669536392) (lf 136354743648356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630279) (lf 666609718919331852) (lf 1630279) (lf 1630279)) (node (lf 892977) (lf 828755800259641370) (lf 892977) (lf 892977)) (lf 15436177510)) (node (node (lf 10773132750418740527108) (lf 6443188276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14966972615) (lf 8781397851398063046664) (lf 14966972615) (lf 14966972615)) (node (lf 140204310388927) (lf 1071957877524906022) (lf 140204310388927) (lf 140204310388927)) (lf 10201251864))) (node (node (node (lf 1188989885655097348) (lf 1144014369366392860) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11363716796102272647188) (lf 900825485033406528) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15504007363) (lf 7010555458514021908492) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 8781695132953935151192) (lf 3211591) (lf 3211591))) (node (node (lf 47832447000599) (lf 12482986042) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911309471) (lf 1053967664244621388) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925227) (lf 7305631311597431685142) (lf 1925227) (lf 1925227)) (lf 3473789)) (node (node (lf 10477894764999764770828) (lf 900814489917128748) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57729259987013) (lf 5460866824533992112136) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859795) (lf 7305703374689027883040) (lf 1859795) (lf 1859795)) (lf 100064886997046)) (node (node (lf 1035927981061849222) (lf 864791189785149494) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728661) (lf 1071957875511640072) (lf 1728661) (lf 1728661)) (node (lf 3383707) (lf 909828291207708714) (lf 3383707) (lf 3383707)) (lf 819738700836945944)))) (node (node (node (node (lf 1138821) (lf 83568924213272) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 1144014369366655030) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769417) (lf 6051198665889813790732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522841) (lf 1044939579503476798) (lf 3522841) (lf 3522841))) (node (node (lf 774698310208405636) (lf 139646433148956) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617327796375) (lf 109956934762568) (lf 100617327796375) (lf 100617327796375)) (node (lf 61029942616135) (lf 7969669061156398088212) (lf 61029942616135) (lf 61029942616135)) (lf 3178841)) (node (node (lf 18143619751945) (lf 704588) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624206496) (lf 1053967664244621398) (lf 106115624206496) (lf 106115624206496)) (node (lf 893005) (lf 7969849206241004863510) (lf 893005) (lf 893005)) (lf 1026904287253135384)) (node (node (lf 1297089471455658008) (lf 100060658843700) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 128106595147913) (lf 828744803935240200) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712130743) (lf 828755800930730020) (lf 16712130743) (lf 16712130743)) (lf 9328869462))) (node (node (node (lf 872488965) (lf 9371981900930087698456) (lf 872488965) (lf 872488965)) (node (lf 516139) (lf 864793389479493690) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 7453160222693544607756) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1044957171689521246) (lf 3309863) (lf 3309863))) (node (node (lf 10805715081) (lf 139649520484396) (lf 10805715081) (lf 10805715081)) (node (lf 136351858475160) (lf 1144024264971337800) (lf 136351858475160) (lf 136351858475160)) (node (lf 127008828350631) (lf 7305631310497920057364) (lf 127008828350631) (lf 127008828350631)) (lf 3391845)) (node (node (lf 101715631349909) (lf 15301640282) (lf 101715631349909) (lf 101715631349909)) (node (lf 8338874188302428700867) (lf 1144039658134208608) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203773452495) (lf 6272613645666841002010) (lf 140203773452495) (lf 140203773452495)) (lf 1138740)) (node (node (lf 12013838499) (lf 1026930672914726964) (lf 12013838499) (lf 12013838499)) (node (lf 129206509461699) (lf 6272631650169745866760) (lf 129206509461699) (lf 129206509461699)) (node (lf 136904768684216) (lf 828755801064947750) (lf 136904768684216) (lf 136904768684216)) (lf 1144040758518464614))) (node (node (node (lf 11074183301) (lf 94563100622876) (lf 11074183301) (lf 11074183301)) (node (lf 3959857203) (lf 1026922976333447226) (lf 3959857203) (lf 3959857203)) (node (lf 6510288929) (lf 7010483400919983849484) (lf 6510288929) (lf 6510288929)) (node (lf 3375425) (lf 8560289157077627813956) (lf 3375425) (lf 3375425))) (node (node (lf 12013756563) (lf 109963377180726) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 139646433149004) (lf 35738356244535) (lf 35738356244535)) (node (lf 8121032805) (lf 7969849205141493235732) (lf 8121032805) (lf 8121032805)) (lf 3408249)) (node (node (lf 50031738724379) (lf 139653412798566) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736550504451858498) (lf 765696606900404250) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 974947) (lf 6493992592248802672672) (lf 974947) (lf 974947)) (lf 819749699509993516)) (node (node (lf 94569074278532) (lf 1035953265466703924) (lf 94569074278532) (lf 94569074278532)) (node (lf 630857) (lf 7305676339897124077576) (lf 630857) (lf 630857)) (node (lf 140204243271870) (lf 8781505954281794551846) (lf 140204243271870) (lf 140204243271870)) (lf 128653061865496))) (node (node (node (lf 110511187435657) (lf 1144016568389681180) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239992635415) (lf 1026926274868248640) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876069) (lf 909828289194442764) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 1252047979033059346) (lf 139650460008506) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1144019871287689398) (lf 1144040757645852748) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 109412288176133265261609002) (lf 828753600967917590) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3383707)) (node (node (lf 10805829787) (lf 94564443062316) (lf 10805829787) (lf 10805829787)) (node (lf 4899528713) (lf 6051162634893771505672) (lf 4899528713) (lf 4899528713)) (node (lf 991349) (lf 972878685319921696) (lf 991349) (lf 991349)) (lf 1053942377691824182)) (node (node (lf 3959775267) (lf 8633941017687197483062) (lf 3959775267) (lf 3959775267)) (node (lf 1613973) (lf 7969876220142187741192) (lf 1613973) (lf 1613973)) (node (lf 3260681) (lf 7453340383171314171946) (lf 3260681) (lf 3260681)) (lf 8412553050711841521688)))) (node (node (node (node (lf 1138823) (lf 1053925882802651160) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 1144014369366687798) (lf 95119232770189) (lf 95119232770189)) (node (lf 12691792317210438467608) (lf 828743704692031500) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277083) (lf 972885284000301124) (lf 3277083) (lf 3277083))) (node (node (lf 1187979) (lf 139646433230876) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 1035937872303718472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 108203214782563847118798918) (lf 6272586620770541846548) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 10330573015638421454868) (lf 15435874380) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4765294659) (lf 1144050653250650198) (lf 4765294659) (lf 4765294659)) (node (lf 7315497005) (lf 7453367393773962166294) (lf 7315497005) (lf 7315497005)) (lf 9328558108)) (node (node (lf 106113677910169) (lf 900822184887795764) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668906121) (lf 8191029983444245594120) (lf 128107668906121) (lf 128107668906121)) (node (lf 1144050661371723958) (lf 7010555471708161441828) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 139647305891926))) (node (node (node (lf 1409392645) (lf 426012) (lf 1409392645) (lf 1409392645)) (node (lf 909375) (lf 900822185827434554) (lf 909375) (lf 909375)) (node (lf 69825364451415) (lf 6125012663782550487052) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 7969876249829001691198) (lf 3424565) (lf 3424565))) (node (node (lf 1204243) (lf 13422362676) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 1117002666804510792) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870068535266394310) (lf 6493992585651732906004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359083)) (node (node (lf 119309428007061) (lf 17046683738) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681079912863791333380) (lf 1144042956669141088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139654017630414) (lf 7305631313796454940698) (lf 139654017630414) (lf 139654017630414)) (lf 13422911560)) (node (node (lf 15235080355) (lf 126450682921012) (lf 15235080355) (lf 15235080355)) (node (lf 1053955576127045770) (lf 7969732104954111623176) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1007675) (lf 7453277330577507614758) (lf 1007675) (lf 1007675)) (lf 83569326391320))) (node (node (node (lf 1122439) (lf 5771788316) (lf 1122439) (lf 1122439)) (node (lf 12282388643) (lf 1053944574500356154) (lf 12282388643) (lf 12282388643)) (node (lf 7181475939) (lf 7010501415318493364236) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 8560262136579375169606) (lf 3522881) (lf 3522881))) (node (node (lf 29139004465171) (lf 125356540198966) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228341815) (lf 136347495645260) (lf 4228341815) (lf 4228341815)) (node (lf 136904835916005) (lf 8781541973183208931348) (lf 136904835916005) (lf 136904835916005)) (lf 3506553)) (node (node (lf 1270064576834265106) (lf 819749695282135084) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 927851487757353094) (lf 999889285082234916) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007667) (lf 7969732118148251156512) (lf 1007667) (lf 1007667)) (lf 1026915282369413164)) (node (node (lf 1026915284114751620) (lf 837769592020877366) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 7969786148149640167432) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 8781541983078813581350) (lf 3162371) (lf 3162371)) (lf 8412490000317058220056))) (node (node (node (lf 900803497552822404) (lf 109956934729756) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11437512784544503578646) (lf 1026926274868330560) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 107598678076773038304280612) (lf 1071957875780075532) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260747)) (node (node (lf 6715326495144419672198) (lf 12885688384) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581121) (lf 6443188310) (lf 1581121) (lf 1581121)) (node (lf 131407411765419) (lf 828759098526138390) (lf 131407411765419) (lf 131407411765419)) (lf 3506559)) (node (node (lf 10671579287) (lf 1144008871808434220) (lf 10671579287) (lf 10671579287)) (node (lf 5973286981) (lf 7305541231908302716936) (lf 5973286981) (lf 5973286981)) (node (lf 8523817079) (lf 8191210140623480274976) (lf 8523817079) (lf 8523817079)) (lf 1053944576715079738)) (node (node (lf 129205167038635) (lf 8486403093894271664182) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232775720983) (lf 7969885227341442498568) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 8560262121186212380714) (lf 3244301) (lf 3244301)) (lf 900803494398197784)))) (node (node (node (node (lf 1204363) (lf 1026904284635807768) (lf 1204363) (lf 1204363)) (node (lf 96768634470540) (lf 1144014369366736950) (lf 96768634470540) (lf 96768634470540)) (node (lf 14564270233) (lf 7453151215494289850380) (lf 14564270233) (lf 14564270233)) (node (lf 3490077) (lf 972886383511928902) (lf 3490077) (lf 3490077))) (node (node (lf 1695883) (lf 102266124582956) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 109957203279944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108608643239) (lf 7969687075554907602964) (lf 128108608643239) (lf 128108608643239)) (lf 3244383)) (node (node (lf 119307280507029) (lf 737366) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 136347495694426) (lf 13624713411) (lf 13624713411)) (node (lf 8523735143) (lf 7969885235038023893014) (lf 8523735143) (lf 8523735143)) (lf 9328754716)) (node (node (lf 105563922088088) (lf 102261024309300) (lf 105563922088088) (lf 105563922088088)) (node (lf 1044953874296258696) (lf 6272586614173472079880) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1693419988264583256) (lf 7969786163542802956324) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 139647305891930))) (node (node (node (lf 4630814725) (lf 13422362652) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 102260353368122) (lf 4362477613) (lf 4362477613)) (node (lf 17047478478) (lf 7010456379322219577356) (lf 17047478478) (lf 17047478478)) (node (lf 3359031) (lf 8781541996272953114686) (lf 3359031) (lf 3359031))) (node (node (lf 5570256915) (lf 786484) (lf 5570256915) (lf 5570256915)) (node (lf 105015911211163) (lf 9150639012831959007304) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266164902) (lf 828759098391920660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408241)) (node (node (lf 119309428007049) (lf 16643981408) (lf 119309428007049) (lf 119309428007049)) (node (lf 15369576645) (lf 9371999957110039068772) (lf 15369576645) (lf 15369576645)) (node (lf 7449944113) (lf 7231862351899992031258) (lf 7449944113) (lf 7449944113)) (lf 1138778)) (node (node (lf 1351717) (lf 6443155508) (lf 1351717) (lf 1351717)) (node (lf 5167947789) (lf 7231871349203642138632) (lf 5167947789) (lf 5167947789)) (node (lf 14093884496544902529118) (lf 909828290939273254) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 900819985864507420) (lf 1122313) (lf 1122313)) (node (lf 837769598262853778) (lf 9371981919621785370682) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15772459235) (lf 7453232280287582666764) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 8191327257303536304202) (lf 3227973) (lf 3227973))) (node (node (lf 10268876947) (lf 105565599039546) (lf 10268876947) (lf 10268876947)) (node (lf 140200686117051) (lf 128649974775884) (lf 140200686117051) (lf 140200686117051)) (node (lf 136355080093924) (lf 6051252714582900473878) (lf 136355080093924) (lf 136355080093924)) (lf 3375485)) (node (node (lf 18143888236565) (lf 837764094731173932) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035941177349128326) (lf 909820591472197674) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 111830139851395718072385586) (lf 8560036935707285307424) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 136348770959412)) (node (node (lf 100066766635142) (lf 8486340043499488362550) (lf 100066766635142) (lf 100066766635142)) (node (lf 1728659) (lf 909828288926007304) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 8560289140584953397286) (lf 3318163) (lf 3318163)) (lf 83569326587928))) (node (node (node (lf 1400971) (lf 5771984924) (lf 1400971) (lf 1400971)) (node (lf 101717107957911) (lf 1026926274868363328) (lf 101717107957911) (lf 101717107957911)) (node (lf 125909316706469) (lf 8191327223218675843084) (lf 125909316706469) (lf 125909316706469)) (lf 3244369)) (node (node (lf 819742003734659206) (lf 13422395464) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028256) (lf 136347495645270) (lf 175926223028256) (lf 175926223028256)) (node (lf 130857655943338) (lf 7969786155846221561878) (lf 130857655943338) (lf 130857655943338)) (lf 83572212269080)) (node (node (lf 14966579351) (lf 1144008871808516140) (lf 14966579351) (lf 14966579351)) (node (lf 7047159881) (lf 828743704423596040) (lf 7047159881) (lf 7047159881)) (node (lf 8523800679) (lf 7969903254934091546656) (lf 8523800679) (lf 8523800679)) (lf 109960491532360)) (node (node (lf 1053944578930204810) (lf 100062001201206) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 103367511432038939215151126) (lf 8191264170624869285896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 7969849220534656024624) (lf 3227925) (lf 3227925)) (lf 9371846792941266337816))))) (node (node (node (node (node (lf 548883) (lf 1053925882802569240) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 100062001283126) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882121) (lf 5534689831825006821388) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 8781623053369664536624) (lf 3277079) (lf 3277079))) (node (node (lf 1207006483456303108) (lf 6443155484) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 135802102669479) (lf 1144019866924875840) (lf 135802102669479) (lf 135802102669479)) (node (lf 125909249589412) (lf 6272568606372032331796) (lf 125909249589412) (lf 125909249589412)) (lf 3424599)) (node (node (lf 18143619768329) (lf 126457259802696) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288670369) (lf 136347495694422) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742797) (lf 1044936278686892054) (lf 7315742797) (lf 7315742797)) (lf 83572212547608)) (node (node (lf 53330676293661) (lf 8634112148975479734316) (lf 53330676293661) (lf 53330676293661)) (node (lf 110514274869385) (lf 6124994647185017716744) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986667575) (lf 8560289137286418513952) (lf 7986667575) (lf 7986667575)) (lf 125353654517836))) (node (node (node (lf 1597603) (lf 1116976278525444120) (lf 1597603) (lf 1597603)) (node (lf 516145) (lf 7379562422871689527354) (lf 516145) (lf 516145)) (node (lf 12765696389844703002698) (lf 6493929530858903093260) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277089) (lf 999917876880851032) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 11543511084) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184537) (lf 1144024264971305032) (lf 136902151184537) (lf 136902151184537)) (node (lf 128108608413863) (lf 6493974571253223391252) (lf 128108608413863) (lf 128108608413863)) (lf 3490145)) (node (node (lf 119307280507017) (lf 16643981398) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235342531) (lf 1144050653250650202) (lf 15235342531) (lf 15235342531)) (node (lf 140203773485287) (lf 8781623039076013375510) (lf 140203773485287) (lf 140203773485287)) (lf 128652189450268)) (node (node (lf 2617548835) (lf 109956934729780) (lf 2617548835) (lf 2617548835)) (node (lf 1486246156249423938) (lf 6493974564656153624584) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 136905708339384) (lf 1044936279626416164) (lf 136905708339384) (lf 136905708339384)) (lf 1117018061242564708))) (node (node (node (lf 10000375941) (lf 15301640220) (lf 10000375941) (lf 10000375941)) (node (lf 12886352016) (lf 1053944574500241466) (lf 12886352016) (lf 12886352016)) (node (lf 6510338137) (lf 6272613637970259607564) (lf 6510338137) (lf 6510338137)) (node (lf 3506491) (lf 8191246189211708604484) (lf 3506491) (lf 3506491))) (node (node (lf 10403111059) (lf 17046683700) (lf 10403111059) (lf 10403111059)) (node (lf 102816283967642) (lf 126450683002956) (lf 102816283967642) (lf 102816283967642)) (node (lf 8121032807) (lf 972878684514615316) (lf 8121032807) (lf 8121032807)) (lf 3424627)) (node (node (lf 7969822190145161576584) (lf 139653278580836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 56630687899719) (lf 720652914045222924) (lf 56630687899719) (lf 56630687899719)) (node (lf 860209) (lf 7453250302382673575962) (lf 860209) (lf 860209)) (lf 15704612970)) (node (node (lf 10773348923200854310916) (lf 139646433181748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714439) (lf 6494019600652427411464) (lf 16040714439) (lf 16040714439)) (node (lf 140204310257855) (lf 7305766428382346068006) (lf 140204310257855) (lf 140204310257855)) (lf 10201333784))) (node (node (node (lf 145140366901257) (lf 864793387331960860) (lf 145140366901257) (lf 145140366901257)) (node (lf 1387172460461588500) (lf 8412616123096857378880) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15504007331) (lf 7305703363693911605260) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 8781695136252470034526) (lf 3227975) (lf 3227975))) (node (node (lf 1252030384833749010) (lf 12483035194) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 140200551866551) (lf 1117018059967332428) (lf 140200551866551) (lf 140200551866551)) (node (lf 61030076801099) (lf 7969714098252183502870) (lf 61030076801099) (lf 61030076801099)) (lf 3506557)) (node (node (lf 1279039888305635348) (lf 8633977040986658373676) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 40136939708425) (lf 5534653800828964536328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 7969786161343779700768) (lf 1859763) (lf 1859763)) (lf 100064887046198)) (node (node (lf 1400875) (lf 864791190456238134) (lf 1400875) (lf 1400875)) (node (lf 1777861) (lf 7305766411889671651336) (lf 1777861) (lf 1777861)) (node (lf 3178761) (lf 972878685991010346) (lf 3178761) (lf 3178761)) (lf 819738701508034584)))) (node (node (node (node (lf 1204357) (lf 83569326866456) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292772) (lf 100062001315894) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287234073) (lf 6124985642184786214924) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162395) (lf 1071961177267748926) (lf 3162395) (lf 3162395))) (node (node (lf 79174300680324) (lf 128649974726684) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015642742935) (lf 109957203198024) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029942616103) (lf 5903651739295679725588) (lf 61029942616103) (lf 61029942616103)) (lf 3277145)) (node (node (lf 48930482233365) (lf 737356) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194036617376) (lf 1144039658134208598) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 892973) (lf 8191210135125922136086) (lf 892973) (lf 892973)) (lf 1053925885017407512)) (node (node (lf 1297089473536073756) (lf 100061329932340) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 128107668906181) (lf 7231799291609604079624) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114783975) (lf 7010528450110397169700) (lf 17114783975) (lf 17114783975)) (lf 9328918614))) (node (node (node (lf 1409359877) (lf 9371999915328597213208) (lf 1409359877) (lf 1409359877)) (node (lf 909355) (lf 8412580091001303466042) (lf 909355) (lf 909355)) (node (lf 53332690034775) (lf 7969669056758351577100) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 1071978769453793374) (lf 3391789) (lf 3391789))) (node (node (lf 11879456905) (lf 12214255668) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261784) (lf 1026930672914923592) (lf 136352328261784) (lf 136352328261784)) (node (lf 135805726941383) (lf 7969714097152671875092) (lf 135805726941383) (lf 135805726941383)) (lf 3424613)) (node (node (lf 119307817394325) (lf 15435874394) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613893) (lf 1053968763756265568) (lf 1613893) (lf 1613893)) (node (lf 139654017663206) (lf 6493974574551758274586) (lf 139654017663206) (lf 139654017663206)) (lf 12214951990)) (node (node (lf 15235063971) (lf 5771984948) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 6493992579054663139336) (lf 113263322349706) (lf 113263322349706)) (node (lf 1040507) (lf 7453250308979743342630) (lf 1040507) (lf 1040507)) (lf 1117021359777448042))) (node (node (node (lf 13221666949) (lf 1053936877918584860) (lf 13221666949) (lf 13221666949)) (node (lf 3557187603) (lf 1035930175722405946) (lf 3557187603) (lf 3557187603)) (node (lf 1585320401457315872) (lf 7305631306099873546252) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408193) (lf 8560199086184591867974) (lf 3408193) (lf 3408193))) (node (node (lf 14161240211) (lf 12214435894) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 6443188300) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047258185) (lf 8191237155624174780436) (lf 7047258185) (lf 7047258185)) (lf 3424633)) (node (node (lf 1270046982634954770) (lf 139653681234026) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1468229559387750471) (lf 999883787524096026) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 974931) (lf 828752502127362080) (lf 974931) (lf 974931)) (lf 900814492802809900)) (node (node (lf 125355869642914) (lf 1144042956669141044) (lf 125355869642914) (lf 125355869642914)) (node (lf 794701) (lf 7453250292487068925960) (lf 794701) (lf 794701)) (node (lf 140204243140798) (lf 7453367402570055188518) (lf 140204243140798) (lf 140204243140798)) (lf 139648178307096))) (node (node (node (lf 684626317392527492) (lf 900825483422728220) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34638307581975) (lf 1035933474257207360) (lf 34638307581975) (lf 34638307581975)) (node (lf 55531981545509) (lf 972878683977744396) (lf 55531981545509) (lf 55531981545509)) (lf 3162443)) (node (node (lf 87421443301523) (lf 109964048269376) (lf 87421443301523) (lf 87421443301523)) (node (lf 1144019871287689374) (lf 1117021358502264908) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 109412288167125515646877738) (lf 7453232285785140805654) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408255)) (node (node (lf 10805829783) (lf 1026915279751970860) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745223) (lf 6272523563778688778248) (lf 57730333745223) (lf 57730333745223)) (node (lf 958565) (lf 999900283084193824) (lf 958565) (lf 958565)) (lf 1116992772475125814)) (node (node (lf 7181131819) (lf 900819986804178998) (lf 7181131819) (lf 7181131819)) (node (lf 118761350267028) (lf 8191237149027105013768) (lf 118761350267028) (lf 118761350267028)) (node (lf 3326217) (lf 7969903260431649685546) (lf 3326217) (lf 3326217)) (lf 864774696439644184)))) (node (node (node (node (lf 1204359) (lf 1116976278525362200) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 1026920777310273590) (lf 97318390243469) (lf 97318390243469)) (node (lf 103972048137830297584074776) (lf 7010429357724455305228) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326235) (lf 999906881764573252) (lf 3326235) (lf 3326235))) (node (node (lf 1302673) (lf 1144040757645852700) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 1053952271081635912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108203214782563847118798886) (lf 828747003763834900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987)) (node (node (lf 88520954929301) (lf 15704342604) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033730115) (lf 125351037239386) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 7969876227838769135638) (lf 1957999) (lf 1957999)) (lf 100064886702108)) (node (node (lf 106113677861009) (lf 102259682132020) (lf 106113677861009) (lf 106113677861009)) (node (lf 1044953874296258756) (lf 5903651732698609958920) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2039929) (lf 7231916400593078714404) (lf 2039929) (lf 2039929)) (lf 9328918618))) (node (node (node (lf 2483134469) (lf 12214255644) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 900822186498523194) (lf 1450033) (lf 1450033)) (node (lf 1576329145255452762) (lf 6272586616372495335436) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3473717) (lf 7969885257028256448574) (lf 3473717) (lf 3473717))) (node (node (lf 1543675923) (lf 622644) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 1144024264971386952) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870068535266394278) (lf 828753600833699860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391851)) (node (node (lf 101715631349897) (lf 15301640288) (lf 101715631349897) (lf 101715631349897)) (node (lf 11953940561512800755716) (lf 1144050653250650208) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1144045712696983758) (lf 7969714100451206758426) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1105996)) (node (node (lf 12013887651) (lf 128649974612020) (lf 12013887651) (lf 12013887651)) (node (lf 5167996997) (lf 6272640657369000624136) (lf 5167996997) (lf 5167996997)) (node (lf 1007725) (lf 855785095410728998) (lf 1007725) (lf 1007725)) (lf 94568200896536))) (node (node (node (lf 1237127) (lf 125351036878876) (lf 1237127) (lf 1237127)) (node (lf 12282388627) (lf 1144016568389943354) (lf 12282388627) (lf 12282388627)) (node (lf 6778806339) (lf 7231862344203410636812) (lf 6778806339) (lf 6778806339)) (node (lf 3547567) (lf 8781623065464292442182) (lf 3547567) (lf 3547567))) (node (node (lf 29139004497941) (lf 126456051843126) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705591) (lf 139646433181772) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608659657) (lf 8191327227616722354196) (lf 128108608659657) (lf 128108608659657)) (lf 3539321)) (node (node (lf 86871821664394) (lf 819749696624312364) (lf 86871821664394) (lf 86871821664394)) (node (lf 8486430125394151096454) (lf 909818392046288934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 8191093047033168429088) (lf 811091) (lf 811091)) (lf 1053936880133685292)) (node (node (lf 125355869642884) (lf 837769592289312822) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107619411) (lf 855785093397463048) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 8560199068592405823526) (lf 3195139) (lf 3195139)) (lf 8633850929201975492632))) (node (node (node (lf 900803498022609030) (lf 109957605818396) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11437512780695877238806) (lf 1035933474257289280) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 107598678076773038304034852) (lf 8781532961585907662860) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342667)) (node (node (lf 711652314142883974) (lf 125357211287616) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356162593) (lf 125351037190230) (lf 35738356162593) (lf 35738356162593)) (node (lf 129207851638955) (lf 7010555464011580047382) (lf 129207851638955) (lf 129207851638955)) (lf 3539327)) (node (node (lf 12819095707) (lf 94564443144236) (lf 12819095707) (lf 12819095707)) (node (lf 7047028805) (lf 5534689829625983565832) (lf 7047028805) (lf 7047028805)) (node (lf 8121147495) (lf 8781532972581023940640) (lf 8121147495) (lf 8121147495)) (lf 1116994971498381370)) (node (node (lf 129205167022243) (lf 9371846809433940754486) (lf 129205167022243) (lf 129205167022243)) (node (lf 48934106488855) (lf 8191246156226359771144) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 1044936280431722544) (lf 3260685) (lf 3260685)) (lf 900803494800850968)))) (node (node (node (node (lf 1335435) (lf 1143997876692271128) (lf 1335435) (lf 1335435)) (node (lf 95119165653132) (lf 8486529194683838267446) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711884953) (lf 7969660049559096819724) (lf 16711884953) (lf 16711884953)) (node (lf 3522845) (lf 999907981276201030) (lf 3522845) (lf 3522845))) (node (node (lf 1302663) (lf 105564659515436) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 109957605933128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135805726957799) (lf 8781343814799604269076) (lf 135805726957799) (lf 135805726957799)) (lf 3277151)) (node (node (lf 88520954929289) (lf 786518) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161584323) (lf 139646433230938) (lf 14161584323) (lf 14161584323)) (node (lf 909415) (lf 8781541974282720559126) (lf 909415) (lf 909415)) (lf 9328836636)) (node (node (lf 105563922088080) (lf 1144016568389681204) (lf 105563922088080) (lf 105563922088080)) (node (lf 1044953874296242312) (lf 828747002958528520) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1693419988130267224) (lf 8191147092427720228900) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 136348770959456))) (node (node (node (lf 9463472261) (lf 622620) (lf 9463472261) (lf 9463472261)) (node (lf 106114751766673) (lf 102260621803578) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966964382) (lf 7305604284502109274124) (lf 14966964382) (lf 14966964382)) (node (lf 3424567) (lf 8191327250706466537534) (lf 3424567) (lf 3424567))) (node (node (lf 10134659219) (lf 15301640244) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 9371999941716876279880) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870067985174806694) (lf 7010555462912068419604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393)) (node (node (lf 6789122479188201341064) (lf 17046683744) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13490495621) (lf 9372063008604333998182) (lf 13490495621) (lf 13490495621)) (node (lf 909361) (lf 7969732114849716273178) (lf 909361) (lf 909361)) (lf 1106016)) (node (node (lf 55528894275619) (lf 125351037157428) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893198023) (lf 7305658325498614562824) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529086) (lf 972878685722574886) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 105563317338136))) (node (node (node (lf 145137145552900) (lf 100060658843676) (lf 145137145552900) (lf 145137145552900)) (node (lf 29140480991253) (lf 9371999934020294885434) (lf 29140480991253) (lf 29140480991253)) (node (lf 15369789635) (lf 8560036924712169029644) (lf 15369789635) (lf 15369789635)) (node (lf 3260741) (lf 8560262138778398425162) (lf 3260741) (lf 3260741))) (node (node (lf 10268876933) (lf 109963645616186) (lf 10268876933) (lf 10268876933)) (node (lf 106115691372703) (lf 136347495694412) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108541542600) (lf 6272613643467817746454) (lf 128108541542600) (lf 128108541542600)) (lf 3391869)) (node (node (lf 18143888236557) (lf 8633913990591875072044) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646665) (lf 118759604838488) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 7453250305681208459296) (lf 2023651) (lf 2023651)) (lf 837769595577647158)) (node (node (lf 126455045701766) (lf 9150422830154240180278) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777875) (lf 972878683709308936) (lf 1777875) (lf 1777875)) (node (lf 3449251) (lf 8781650069469870669862) (lf 3449251) (lf 3449251)) (lf 6863008534118911098904))) (node (node (node (lf 1663115) (lf 125351037075484) (lf 1663115) (lf 1663115)) (node (lf 105015777091751) (lf 1053947873035239488) (lf 105015777091751) (lf 105015777091751)) (node (lf 128108474179749) (lf 8560262104693537964044) (lf 128108474179749) (lf 128108474179749)) (lf 3260753)) (node (node (lf 1253401) (lf 13422477384) (lf 1253401) (lf 1253401)) (node (lf 175926222913568) (lf 139646433181782) (lf 175926222913568) (lf 175926222913568)) (node (lf 129207784521898) (lf 8781442895090918227990) (lf 129207784521898) (lf 129207784521898)) (lf 819738704393715736)) (node (node (lf 14966841503) (lf 94564443177004) (lf 14966841503) (lf 14966841503)) (node (lf 5973286921) (lf 7969660047360073564168) (lf 5973286921) (lf 5973286921)) (node (lf 8523800663) (lf 8191264183819008819232) (lf 8523800663) (lf 8523800663)) (lf 109960491647048)) (node (node (lf 1053944578863022218) (lf 1026920777310109750) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1777753) (lf 8191327221019652587528) (lf 1777753) (lf 1777753)) (node (lf 3326229) (lf 7969876242132420296752) (lf 3326229) (lf 3326229)) (lf 83568655695896))))))
set_option maxRecDepth 524288 in
private def p25955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c01f8f149e6715c47994f4f8b663d3a2e0c5af0b813cc602a8f309df3162c77c4ed780fa3b5a75fc04d1d7d3ef60288e8e875f01fc1d7409380f2024a73bc0591ced077602c81dc876701fc1d941e180b207820efc05903bd078e02c81e283ff01f40ff41f980fa07e20fdc07d03f539f603e8e7c86af016c1ab40f580ae03d207ec05701f901c602a807080ef015403b408d80f20232048c079012103de02b80f680e701540394e6d80f639b20abc07b02ad0d6602d835886b7016c1ad4f6382363d8a754c3231d513eee0218e90834701140d141e580b207922fdc5e90db617ec06d4fb981fe3ce27dbc45f06593c260b78057022e3c227dac0b902ba053a7d9c46900513ec60b780fb80ae03ea7d7cfad1e96062a7d6c26f1ea13eae01f80a7011f01e40474fa9808e01e4054808e86bb016c1ae4fa782e6110a33bc64b0ced3e960218ec480df01040374fa38be2183e36c860e9f4302dc08080e69f3f0a841234f9d82de02927cdc1a903a53e6604b809908893e5e02a804300e53e560218e9a9d070e34039486787ae3a0a42cc85905a6219a037c11900dd3e4e78885e69f2318443324f8f9e9606427c6c6650ce31b6c3384f8b80fa02921d8c07f07613e26058819a9f0f053437c4f85851e0bca1dac07f07693e0e02c80a49f030de41e94f7f813209127bec02d01113dee04c82469ef30c647bbc36d06953dd608380e89ee7025c1224f71859a062a7b7c5eb0cf9198e33186d90cb20cca362c6e10d8a1572464c2cf11913db6018805e9ed70bd41234f1380fa3c4a7b4c0bf1ecd03e602b80f89ecf015c0be80f68cbb1b2432e4f65835608727b1c0bf1e5119b6325866c9ec30c041234f5f8d92197419b4f5d809208547adc1ab03993d667a082fe9eaf06a478b4f55810a01847a9c5eb0be93d4605d80e69e9f0f5c21784289e6b15b479a4f4d867a1202322c6e10c893d2e30286249e93025c1234f478162091a7a2c6810c9617e27a1c0ab042e090278ec0790156085c78e4f418d9e194279fc21704893cf62cd8f3b8b721b3437086de9e33025c04f8f189e73015c05f80f89e6f3b442274f358aea166a774c6ef0d2b1b8434a46439dd2190a367c6d10d9d19362b8824d04c50bee17d864d0c8517062bf84330b813cce12682608dd71bb43758ef09e6302b408f806e9e573cac1794f2f83520732796c0990a653ca602b817b1e513cae05185329e530a0407a4ec380863b0a793c6250bd71b242f54f258dda190a791c57104c23bbc2cd45f38db617ca73fc55d0b7239fc3614f218bca170278fce710d5518b62ae862d0d553c76024808c8ccf1b243334f1b86320fe41a84f19808201ba302c6c90c09180636c86009e2f016413f81dc8c2b1aec30a462b8db218aa78ac05500dd184636d86109e2706ac0ff4f118db2198a787c30505dd3c36310818c82b301ec0ac4f0b812e0902784c0bf01e93c1e30086d90bcd3c1636d85fa8c5b1bb436141fd80fa07f22eec5dd0c591ade01f806e83af1bbc37086b6839f073c00881d682b701ec063815a9e0701640d481dc80eb015403a46bf8a9217862f086be92fb15e44be4e739ce61662780c05b06360d6277fc013004e073277ec5bf0bcb1bac2f286dd8dba16e273ac07b02b519062ba8e748bc7178c3204ee59dca190a77dc1b3036a15aa77cc41b1def13642d24ef5830a113a779c14d02cd3bc62ba86349ddf1b34319c6e10c653bb62c682a30b5119362f2864c9dd716042e04ee98bca193417e463d8dda18f2773c18705f918d62d785c08bbf18d417e85df0ca13b9637686309dc7098c756c5b91d5a18d22cec56d0b393b8607282748d8f1b1c2ae4edf8b121732349c6ed0d253b7634986ed0d951a0e37686829db70b0c162825903f5186e30d8ed98da218d276bc1b903f53b562c384051da703941fe4ed18d9e1b4435242738b020b4c1394ecf835a06ac1634ecd858e3b2e03e81ab03f53b261e28ea09d8f0b741614ec580aa02bc0374ec380aa0e5403a4ec1833a066c0b883089d7f030c0704e8786463a1a75ec0bf01c13aee5fc836b17e93ae6070802303a53ade04b8099087d3ad61e2817d087d3ace04c80a303352fe61be836917f10d5602d83549d6319a4303c6bb0c0d126e24d84a50ad5028604e80a1005111de2b784771d5f16e43578ead8da21b8a755c1ad035e15aa754c05b077e0d52753c12d01c13a9602d85a50b160d72751c3c901493a860b9843e9d3f162c2d54e9d815a05bc08f819a9d3702b402a813700dd068e056805502720e44038419d8346025c0ce4e998b1216a274bc4e31d2b137c749c58b0b513a4602a80af00e53a3e02a839300e53a360588e8b860e091a744c3d30cc61b6433c4e8780fe0efc1d7444182e6066a21ec441014610f2742c5b905f61b7c370864e9d0716cc1d185071d03109c2dc86931cff1bb436e4e7d836207e273dc56d0b3611d473cc6cd0d5b1b84356442b8b660e8c2154e778966079273ac59b0b7e39ce3658e718dda1baa737c56d0af2102c2ce4e6d819e055a735c56d0af61672542c3db07ba00a2539c5b504a20b3415a41e583620792532c5b3085e0f5c2134a6394c6100c2038a6494c7298c2068a7294f329e44f7840d140d29e6201840713e129a653c8a85080229a2107c23d0a1e083a2ccc56d0b3139a61e683d115bd) (q (ReplayFast.packedGroup 6 0x3192076c3f91e363ac40764b5d806a2d6c7d086010be12d6e0b1808496af118c27c46ed877600e404446db80660d9c1a586b79f2601820adc17502b5191e231853289530214311818c88af02bc1ecc0451d1d036601c83bd011102f66da80bd01b236bc1ec8bcf08ae357c08681071bca32ec6798f631bd9115e6f280b108ae407c679445787b22f3c22b810b07d237ba22bc3d9179e03fc65d81030db633ca1ecc3d91abe379407f80af1f3a32ec78a8101001e33cc7948dec87b302bc80c8dec864f05ec07b427188d63eca136c4a9095e15aa12fc0b1202d036611580bd01b22f047468d5b021a041c6de8cb919de3d8c80e41c5864e0c942b540d99b6a03647ce8dbc81b336d405e80af197203646ad81011b7a33bc1168f0d1b9103666da80af045a406a05ec0bd1b6a2d5c35b8df11bca0c041658d4716b62d7411b80d919763d8c67980bb038a318c016805f0dca179c2f482690c1e17cc12f8085010e053c28a82b11fda0bac0b88d5e84bf0c040af8d5f016205c47ec41c599763d8c67980bb06022d6c5ae80ab1e86011c6c881a700623db437285e70bd209c413686010baa18a407483d9011a08040e281c704c6115c7e840d98602351c017805f0bce183c06c8c6302c21bb467986e504da191a06cc02f00be17a478285e70c1e351c05c83011e8636446f980d904be191c67986ed8dda31746af82b11f69191e017805f0bda189c2f3860f0c0202e416586e501d2053c0a8826905620ad4175864702e21a6c6af8a65031937ce055830102ba357c0b8819e9be32d5c05e8ded846237b236dc0b1060e05bc0cc46b796ae351c05e8db5179e1b6c6f280af06023c347ce86b7048233cc65d8c632032080405d803502c2357c04285f50be217dc77586050c1e189c0bf80e902a206342178df09bc70e2c03846b79f3a32ec0578fdf1abe05747868cf30176015403c86b7027a37bc6f182331be240346f946db96ae37b46da8bcf017a379405782471a8e3e7465d86db18c6058417a83071abe1ec47d7812519e51b6e7ce8cbb00aa00fc36d86b71d3633cc09e8d5f1f5a37bc0ae86011d05409e1c28356a04b00b41bc83bd204301847a98086a03f05bc18381210331404e29585ca9fbf02bc80c4f9d815e2d62786c1251e523a060078f149b9f18047864d4388ba120262ec17b06020a041754b5980823f7a5abc22b01791b6e02a81250d6d054e02b8f9c817b36d45ab8d4316b236bc8098bc1203e317401686db20423a346ad9025045e376412380991b9e01847aa85e70bda082c0f4860f0c4e053c0a9818d017a112c7404dcf86be0e041bc836d1bae373c6e8831b09420d5a812c3011b79408e1828f46a043057c0b08d5b197202c41828171033204b46de501f9b6a02ac36d8f611b7940761168dc8a037372480cc305048d405e023808e9d1b36d47468dbca02736d48098dbca02b094c1635013815e36bc1168f611b9140460578e8aa01f13fc0d7845d03a540360bf8ea2a01714d4299900988c613fa803c44d07a5401618a8348a00702fc07e5001831a021c311c5f30c453fbe1e48fee9fff0f141ae4ffd878a0d6a7fdc45d09fd3fe67b783d29fef05ec14e4ff59e4e06327f9c31b1fe30f141aa4fef8b9214d27f6c5ed0c4e3a140c54ee59e663b9415a4feb877a021a7f4c39100e93f9e0b080da8ddb05c409086ec9fcb3c9436e4fe186360d527a5c0270685378e22483f5031a3d2c0744db59fc236d41158de29fc70fe40764fe1844608946d74fdf82623c52531ca6303193f760bf843e9fb70c6c1ae4fd9825a0662024c049011d3f5e75581d49fab17ac0314fd3878e0c6c1ab4fd18aba18c27e7c0431e293f3618a834a9f9700fc0474fc9817e03d27e3c3c701493f16285866e9f8717242214fc18b920bc2531ca630c493c861408f0782f603ea775c0bb0bea17c42fb86050c1e189c073814f031609a415882f505d53aee2f580669d73011c0494e838c422fe6226818c94d317d4531c5fd01b51bb614080fa8dd316e4373c65505f90c86190831f0ad51b9602f8f071ea11b862f285bc8dbf010478a429d817e03da14ac2950ac60a7236dcdc9045a36ba36cc5af1e4119062d786408da3130475d46c9809a3ae2363ca6314d11b0602d8e828d6f02bc35b46bb8b5e3baa35cc37f17f113be2d884ee89db16c427644eb8b6213aa213c5b3084d09962b8826484c715c413142678ae2099a130c57104c1166e2b6859a8b7b16bc2de42b58b6a0ad2214c5b308510ae62da82b8856f16d415b459f8ada167a2dfc5af0b7d11ce2b7847288eb15bc23a406f80ae01ba357c6d10d8d1a1e36886868c7f1b4431f46a98da21aba337c6e10dbd18be370862e8c331b8430c45d98d9217622fec6c90bf9175636c85d48caf1b6433746558cae1952324c6570c9118ee32b863a8c3f195c30f460d8cae1832353c6a90d4d1a6e354869a8d131aa4344461d8d52187235ac6c10d711ace36086b28d631b04358455d8dda1572350c6ed0d69192e32586a08d23192c34846818c961a02330c64b0cc11a7e35d869e8d1f1aec34746278d76189a2ebc6db0bad196e36d865a8c531b6c31445b98dd216e2371c6e70b711b7e36f85b88d871b942dc45db8dc616e22aec6c30ab9002e2ed800a8bb3176400545d78bae002a2eac5d500153a9e0268ea69f7f) (ReplayFast.packedGroup 6 0x1d340728cdb0ea61c8c21787208ea701f40a687530f2e06140f48cde8e9b1c24217870a8e4f01ec6a487271f0e1c22393c0e51a091c5e0a68d488e27007c0ee469b8eca1a6c38b46fda09a113a34dc14d0ece1d343b485b5013a026c03d843f0ec63d3c217869b169e1b8a105c6390e26082c38b8765029a01e403d8c3b01061d82105d0870c721c4c37e87230f2e15b403c807d003e01ec0a682510b6a351461d8cdb041616e432482b704de07746a0471583d60e8c6f246fd8e261bf42b685b50eaa16e431d87270e4a1c540e08f328e4f1c842b685b50eaa1b74349807f00fa3fec393871d0e3e0e8c532475580fe01f428485130e4e3fec39246fd8e2615b42da86fd0ed21b743498765029a3d3c3b146fd8e2615b42da87550a2619bc36685b90c92094437e82b7029a39ac201878c8dfb1c4c2b685b50eaa144c33786cd0af61bf40a687928dfb1c4c2b685b50eaa144c33786cd0af61bf43c9c78d08063baa37ec2d705961c4c37e856d0b6a1d5428986dd0d26027404d807f00fa3d3c3ca843f0b9e157c27f47858a6a140237ec56d0b6a1d5428986dd0d261e143cc86fd1e9e1e4a3c2c5b50a261b743508251013a026c0f58455189a2d3427682cb029a145c83f876d887e17423aac57b0ada16d403f807d0a1e19bc366859d08061d543c98ffb0f211d5612882d518991d466548c9702be3052389c74d0c72421c00f81dd0ea609442b685b500f61c4c3a8814d0eaa336c6a085b904de1db237fc19b030a34c231cc6390e921bfc39887850e551d5603f807d0ea91d5e131863b0dae16723aac5110a0e1d547fd87568f0b01e403e821f037a16d42b687870bb61e143964c9580f201f410e4c8b88ea18de3588636990f092c06b82629907092c13146ff8dfe1cc23c2ced91e651ce6650815f18191bfe03c807d00f61bfc388873d0e7205340418c368ebf13343a146ff8402025412281eb003e080403f800d00fa1bfc3af8d3903a23fec3a346ff8402422c37f878498cb15ec2bb876a98ab081c1018c64988f3ab479947858e3a05343c24c398d9a18cc799475f80f201ec103820318711d6e62a82051b291c6639681c10e851c0603e8c950e02057c0b08ca48e03325403c807d1822057462346ff8e7a1c4403c807d00f605340418d391872080c61b46fd9e121c9a37cc3a3084d18e631c8711054e1bec06b872c8c730074153800d01c2421c03e807b0c721c5c38c86f90e2a094413186310c7a1c7c1288ee08c730074153800d01c2007c0ee90870c721bfc37e87008dff1cc431c801d054e0034070908700f201f403d8c8301ca1cea31cc2a70ebe1bfc3ad824d04c618e430e8c87030a1d9a643c167029a1d92641cc8719060c0c6454ee18b0e039464382749907320c603815f1909321e64382b3190534ee2c38ee08dfb094403d86fd0e12098c0a686311906324c792826f056d34e603c807d00f630cc69c82051a75422e006801f0399422603c807d043d421e04d801d01f93f9624c856a969b16d403e807b05722d347f246bf8d7e1b0a696c6c30d6211ca64ac07900fa01ec61b8d2d02c63252842c6b509d941fe3ce82d70ec941ee10e8f0d812a091a3c4cf0d09d91e1e03f807d0a06143428587891ff61e1a784c14d0f3134ce2da866e8237046c784830a989b16d483d47a58a16140c3d24c3d80f201ec61e907f195605846264c3d987a34ca64cc63b19311db632482b68ed301fc03e85090a261da43b65083849a3b8a7a9c02d00c23d4c7be47699ff61da2840c0950489326636b859a987b32640b18c3ca0ff05740af8c1698a30584628507d8362077a83dc50903d61b7479282b4836f06dc0dc856aa0f315ac0dc82c6a0ef2994201842f204f1a54351844e9f1b06a40ef4e5d86320d447c683aa9aff0c6c8134325864a0d726becd7f1cba112c6be4d7f888e11346bf408d8156084c0464e7582ee0af473a50758afa16fa839c0b120e305c4052506f816241b60b980a4a0d70de470a5069878e0d6a833c21120cb06ac0fc506382e20c141755061815a3f3a82fcc73006a332a817c50b205d1bae37586caa0bb0ee41db8c18a0b708f474250598a92178436946b78d6e0d22774cee9085132e61b68cb9069d415e01690558772021a829c425074941461bf83791a2d413e7a98084a09b1a9c371504b8076036a824c0b7017630222ebc5d70bd1411e028904588fe074a821c05100514106056813900e140fe2c9856aa07b02642e48532a07702640ef801100e540e60ba80c701f940a61df9028a06f0b2c0f382c08d331a6c37a86990d6a146c275854d0b7940d676c8650a0670b6c12982c0918b2314818c4cd117d40be2298474a05b146c2df502b8a161b72814c32306ad407e2d2855f09054076125863b04c1406e28685daa03307d41634fed88ba13e27efc2cb05853f6630e86e29f6714ec2de4faf8daa16727d6c5750b393d8e32d867a9e87118422f80289e533d0417e4f0d8d6a1b0a775c4cd0b313a3e0fa84fa9d1b16e42a5859c9d071b741268f25057137ce79d85989be307d41604def9e7616720b4c18702d137b67a78dc98d2e1b3c2ce44ef88aa13ba6dac079015202926d7c00f0399364618d838306a9357e0c586230109356e025808e9a8f01340e94cf38be61992677c31906e632ee1a58cb99f26018a62ec229046a))) (q (q (ReplayFast.packedGroup 6 0x43de2e885cf0b1e433287ac5890b9d43ce657844b19ad3a0e2da8e82a1e316bc2ba8deea1df3cec2cf50ed8aea15ec2b9829f1325273e2d785b1139d403e2018dee98ab130c80744958afa12523adcc550eb543ae0b681569fcf02e47f350a9806e42a234cc51b0d312d6e01a8b5a9eab00b47aa46418ada1902874c17902ad42ae01a90aa822f05bc08b4717854e1c5a7c2c17b1f093b860638ee0a05f130c81750e785a61aea7e0c17f1f811b0605786c0a173127485c4799807e1e62872c1791cd93b5e2798ed6a1c70f146c850e18ae216d436150df8ac60b0286ec6cf0b35436e12982969b9315e46e48a64a1b30b742e64b4f85c22d3a86bc023001e074a001c00303b143562b384baa1a711742414f2f80863cba868c3150699433e07d9003029143361e184f50a61431e1e48d3782fe3f0a628ce251c6213a46f54ae58a0614342858ae4988331046288d36967f160c2bc857f167d133e26790c69cab164c22d84b4920f131c48346d19caa1b42865c0af048d3b3616382111d991ae672a86b9180139561b68e54a1932414863c4d31289413e016904e83a306ac0e84e738aea39cc2de50c5862e0edc1d250c3858e0bca66fc4a119bd43060d881faa09f413c02f403d807a0ddc2388334a17f20cc42381c1106942f603f805705260a3477d856b065600a285dc1f5043142e62af8565216f3bec0ef466386ea0ef401c8315216e198c6f250b786ea0ef401c84051ec70ccc7b183d29f0f02bc7c350b580ee01d404c801306a939fe1258e7e810b058c0425001806a40026afc1631abd31060b1815d188142ce2b08569053d42c61fc80e8810b083404250af847a0bfa856c0b701b53ebe2bc83fb0d123eba855c163010d3f9e01a8fe69d5b00ec756500182c64002627c035189d2f661b08bd8a153083404450a788b6120224ac51d0929429631d82669c231824325843886f742945ed837b1c2142961b8836317b1428e2bc859c9ddf166c7778262a1431bac79a509f8b12169284ecc991905426e2a882629cab0dfc1c08e54a133116c241509789c6138469ac45b090d12f63198266897312f42af84b8989f058c65d4c3f987e34d40b08c4e987f058c0ae8c3ea12b180407350938aea16f25cbc31907492de63668b6b8c6609825b4cb6916f62d940af8b7896d32da45b58161172d2da60b1815d16d132ee5348086801342345ed40038012000c65d50918b12169a847c03300c20cd432d85e8a11b0db41bc8e10a10f33cc043507f8a161bf239fc58d0546169a39bc73f079e1cda826c2a50b511b6e18a86daa01f40bc31bc63704c1399e18a83329cb317a432d83329bbf2f7c0848b8c9bbb04045c64ca99952041c0868c88995332a40818ce29ba739646ee8dd3091a377a72cce671cb2123c72d4e678922124c73346478976191c25e50098b1a169a7f4c51d0b793f5632a86f69f47023c1104f8b85ba0c327c3c39500ed3c262f6866906da0d24002806089ef13d427b84b49dd707fc12982c29dc305d409380f69d5b05842128feb1f4605426f2c31506c60d226cac3d31faa19f26c6c03f014e01c26a2c0451fd1006e009801b0042009c54283ee9a7319743394cdf878e0d5a280c4630a01336e2538f8c992f14a423184b498cb172429b4c29863a0eba0a8c0b902c205425a7c5910b992d3677d81dc8f4f10940aa47a1865615aa08bc11701ed1e7606580fc8f33029c03944f1878613c419583b48f2f01640ef801f01491e562c785ca8f2715dc2cc478d808201d23b4c55904c91d9e22a84728ecb164417085ce8ec305c47c546998a0610c434c85570a9e13ac0eb85bc8d3310c428186990ec11d8e2ba85988d37116c34d47618862109a3aec2d305f9024e02580928e5301fc03e900884171cc405e8639013a026c105872f0e8a1d74394858903d20bcc29b874b05ae1474707475d80fe01e4006807d0a06087c80787468e5318e410585a90b4e1cbc3a285850e62094405e85b500fe01e400e807d003e1ca43a18ffb0e8e087c12e872d08b211ec2b5857107aa39fa394c46d0e511d661848755846e15223a9c571188d1d065dc8db906ce36ea394c41b09bd082e1058731017a01e403e821f037a1d24632859b0d9a18cc799872c841718e426087290416169c3a0874884171ca41058741898e1d12105c7290c7202743a487450b1207a439d85370e96147410587408e531cc431c809b0e52162c2c782f30e92027403f807d099a1cbc3a1874b1ff60b5c3a385330a36383a394c4c10ea6133426987430e521cd23a9c6390982169c3a4472988b63d3238fc58b0b4d1c5e20f85a88e2b15b42068dee8dff37ac63982051bed02f605e87308417027404d8433088638ba0f4c09d00fe01f42af858b0b121e1205ec20b0c7201fc03e80bd0eb21e6c3c581e90e2a1eba0f4c20b017a18e43ac807f001a01f400f8ffb0f4e1d740ea81c103d2363234dc4d7090102f605e869b0c721c7c04e809b00f61e3421f8716817b1a6c31c87290f1a1c4c2d4807f00f601f405e84250136025403d841f0f1e1c7c37f87068e5316243c6878f08621e52393c3b9076e30a234dc69b0c72027404d807b087e1c9c2c482f30ea6352470582d720fe053439447538ea61e5c219879c8ea710bc21a87a08e4f027404d843f0d3618e4843809500f616a420f819b0e4e) (ReplayFast.packedGroup 6 0x481c2b55205859e27428d6c8db11da0b3447d48c9a40a232446547f38fe646b2907c29b241b032c2b5520b86d60e045ed520988ba13fc7ad8482a40f095412b8028a40b0b4c16b88dc9d072b841d18b1e93ab15c4741481b859e0b4c4ea480d901a206c21a880ea407207c2178818818b030c062856aa39f169c8e785a4a403093412589d8a3ff30e479a51fd8af22b328b8c59b1e6a45c28fdc577162147e61e883cf151d44268849092a3ef0f141ce51f5957e101c58951f3841a413a8f8c09705e113ae22a84ea9da710d476947638a3641643b14ed387ae3b4a893c63b224d474e8e986dc9dd319c433d45bd8afe10d41eb8ee90b7947be410840b160147b620184111021403e2b6900ea37f092477151a38b62468a31bc63708e93bc621a8ef08ab7156c2144ef18d9a1b2c34a8e711de210a2375c5750dd537b62018dec9faf01447eb44ed8742109a0ebc51b237e075c27651eb9e8a0f4a8f4c6570be1479e8e98630a3cb106c5565185883e0aa21fec263230a0ff28bbc25322ee436a8e1c51b238545d60e088ac8d5f092c2c386aea04f10148138a64931f15fc2c0898e901b10c4219880c8d6b1ad422a84eca0f341e48ba47678b621d9a842c6c308aa421281ad03504c5182e319860aa3c73b7c1e490f49f8f0f0421f405b80b63f1a8f0c0ad00ed31561258c54a3070f5c21791831e9d477e0e2835ca27315bc89c51dd890201440e651db8842136c84f4ded8af237b28ecc3c9087d475e28b82cb1dbd43c62b690f0a3ab08f435f51d38d2610a2569c5b30b622b4a8d0c42123414746219857ca39f108415451cd87ae10bc76a51cb854a16aa8e4c27f0581471e17882c2a38b08f42a451c38a322cc28e0c23d11e946fe28d85810b793b6e16e8edaa37b092c771518d88b612128a7c42d0b9d26de2d8918c92a7453c4db8952a37716cc2d88b1aa07f116c81f51958b6246526f7ce8d0c7609842aa85511bdd260e4c185070a1225b24c1cadd0a2a260a8dcc4c71271398e6c1844b1cc526961e783d113491f6e2bd8579131d1f663ed87d9080a269a3edc40f08021f6a8dbd1b7138e10bc4e151b7886610c44dd47dda36e1f7420589bca36f104420187daa36b134c45a50ef8ada43ba4dbc515136d46ce16182c500fa46aa8d8c07b00fa0b128d7c3c91d411fce2088403081a1fca8d6d1ad0816104c54f51ad8fee101c4074d75888e11346ba4d739ae6112c71f51ab84b2096c0144edb858a01f476d4ee38ae23b8a8a3d147234946a616e830a94ff16cc2d88a7e9d1b1b5c7464edb85ba3b6a8d3c5790af6281a76bc2c11dae15aa8d2c2dd0b9d468e36e869308551a661d18698a3430a9c2d651898a064622132c1bd04c9467e201840d154d39be7378b12a33b10cc2bf851b0b7925ce281897292b3143c4ac51418af2101c8a0519b849209828b1c2db04a6458a8ccc4bb096e465e1e383549ce710cc2018e72a32b16bc2d98b24a327052c8c8c25305ce0b0a8c7c25305ce0b0274fc4211d3d46362bd9140a31719bc32782fea313143c4c4518788663bd28c2c6330d09460e34b86871da925ce286850f12e545661fd86870d2d43de87b9158a20f441c2a585550ead2dae73d86cd0ab22daa31bc5510c6d12f625e859ea303100c2068aa2a2ff0f5c213512f886244ba8bec1c1114d1da676c8768a2f7164c233856aa2f310d42188b06a2ef4304160516f8aca15848b7517583f60b1a883c56d220d45ce2b68deea2e315dc2bc8b10a2df076c25f4df38ada37ca7a0c1871e8145b62b382c0a2d7034c6415107a282176c2a89106a2d3141c5624fdf830e1d72778cef102963f7a8b3c2d31d094596129858d0ad5458e86d829f054203da8b0c25305913abe0e0889e8ecf3abc3b3515d8c7645728afc1dd097545762a88260a2b70fe4610515985ba437a2c2c4330b79157612585850ab926462bb8990a2af10cc36c4e6b8b260a6a5bccb791cd545562c485caa28b15dc8a251538382454612582608f430ca43d050a5a14a16e28a7c5090a0e254280ed01d0b71453612982db0585452e0c386e8a293141c2828ad8993f327c659815f1849451e2b18ec6a28b13142cd514385ce16442e751418ae237ba89fc4330df938d671b83611c69437e86f85cea27b0b1c89dc2c102ee055a89cc5b108aa141489bceaf08e92de61258b78a26b100c57d5133881a10443fc513181460bc2897c43315ed44b62068407160944ae84b8488a01f15e4807511b8a16446a132c24b04c944a611b82fe9eb33d642ce44ef8a0a13ba893c55b04c116fe2c082d30b7d44962da85712105448e2c784be86570cac18e8480837306e40d58482a2134424378512189a6166214cc299223f05d40638156a1ef0b7487b511d899a1522881c5af2205446e26690eea13719bc2ed86cd1db2426c2cd46d189aa116c36850a79fb205aa7f4c4d5214d15f62be8fe88da3162c25a44bd897a1b3235cc6d10d71446621a8b02a22f10d47054f4185fe3d042cd506ba0d62f7a88ac01303a5444e0b6830ca223433c0a34ed19da2167a887c6550a8a0bfa375c6eb0b3944362bc89c28d6b1ad437985bea217072c24351098d9e3cd2883ced904c541d628e9074a20b05b405251038cde1b3479a51018b5e19bc3668762a1ff133443d50fd8c36099a87dc143072204fa87cc1b103fd)) (q (ReplayFast.packedGroup 6 0x2f7403d8b9f098242442e492950f352e265ba874917120a8c16e863897673c6c7c887a69713130403e8bb3177e01ec5ce8b890b1e007c0ee84c10976159c5e34b89891609a413f828109722e242e48bcf817603b45e84bbf89822e842c78095001a007c5df84b9097617242b38247178e450c0e98bcd8e8e499c0f58730978f026c63082ea977f007c78b4bb3803e3c5c03e807f179e08ac5e04b6f96de2eb41068bc69743163c2318fd496eb01fc03e807b17e62f345d092c716ea1ca45df87af09d22ecc5fd85c925261e6a5f3c09d013611125dfc07b174201f45e68015004200345f391b305661dda5d9c07d179a01fc5f984e917f602748054b7580f20254006807d003e13045df873f03a62ecc5ba92c9848e086a5bac07916ea01f45e682070e552efe00f81dd177e01f41158bcca58f1d142618742a58b2fec2478bbea587027484f8532a583009c012825ca53f116c94f52bf8b62141c33752bd88ba00940fa8e8f1ff64aee1e183aea57301f403f8ffaa2170d0488552b783ea42ec88ec21f049f02ac04740d5849e0354131502f8a16447273cce79205d273626684c7139907660d381d8a56b15ec64c9150a2fb45f449b45598ab20982959cf110d194ac628586369f273e4c92f4f3b9e76451277dc5131df54abe0fa90328c5b18b423952ad9e221962955c50b2553114c69647678a0a1d9a953c57b1e5149761e484b490571334263882aa40700ec92e480d901a480c41452a58b260a7a951c46309f548e66e18d0704de38328f1c16d1f11451e0b9816d228d46a616e91e3235243d215fc2bf21ca3b5a8d4d23923514a86231852709f53b961268ee4a53f4a0425f522386520ed2874c0c5005141be14b829b02f6483c07b4efb838218da730c56b097e3bec7304fd58a4e12d27a5c0111e95398614481dc9ca3149c5a74e4f815a066a704c3c920dd376629391549baf0f241e08b569bab05e491144b78b1e149c25b4db39baa08a46d9418f8896063a531c0b714c534e618b83a71a720cd215ac2d704a20ad237cc3d70df1374602780e09a6307d416282c1019a43a261dc3c90a6530d661a8d31187530d60b18c3a9517058c0ae8c34946338242488db693d72a2c51882d713d532b60d4828f03b929ce29785310792173a17dca73059a0bea3aecfd50eb9328e6518dd71c9e124c7304ca3994637442468dd8994712442478e509937326c60d4c939926303a64ecc1f193a057c6574c9b995a057c64d4c939926057c6514ddf8466303a61dcc4b02ba30ea698c1611a61251631189450986252a311c4cd098e25020c9c1632156188c0c94ceb8e2602925eac03100c12ed66ef8113020e340a5c5cb8b0226041c67e4b8b976a2e2a5c2cb85022633aa5dac10917a92e165da810917094a7605d80e8a537031407052999d56351a94bc1b703f14a562128be0a5272fdc2128bf2a5230f046144f27820e3c9a947c1b10946077a946c31906954a2e016806093df15ec2bc89eea50b003c942528984a20ada943c17d01f50756028802906760752942c02506853e3e9418f8f01cd4a0e0808c148cc319842fc4d75808612040e94d739aea35ca940c1b103b949fe05f8f1901e949f62c581e2a443031c910527b80823af293cc3bf06460d7293bcf7b0a69401e85c8f8d090d2dae1b490068c6f2dac2a6863696d72dac2cd5275885e113a0eac05103a91d661e083ae8d7b0b2c35e875885bf065416f830ea4e71acc37952718ada440a7d9c6ef1f6542162b79084a4df015c8d980c7005149b62128d40a4d7124c2478e209e1f05c478752699df60782933c07d00f2086c3955265876e00f2931c3f5243149861fb8de4a4bf0c641a4525d862a0d8c199525b89ea14ca92cc08f24af004c1d7525588ba13ea675c10719d5453e165914ea4a7118c74752519faa4852927c4f5076949360a68f4ea2d745ac1f7524b88221d5a793c18b1e4e01822ebc5d700c549261fc86b6a2db3a3c0fa916ca48f0cf434d5245836e3baa921c4b303bd021601a8084a0ff040490c44eb8a0a13aa52bc5af14ad297e2d78a5e822f02fc08b4e7f8ae239fa7bac56f20fd3c261bc803300c11ade0838f0906da181c7ba800700021ada920c23f014948fe06b864ca47b15e42058598a2431b54890461b9de6186c3264f299e52166a91dc24d0eaf035c3ab5239a0de0c2291bc2e3014940d681a9214a46b061c2274cc7998e2f7c0818d02a46707fc10f523188621aea917c21106020b12916c04500e948ae27d8e7d097d1e065898b35085e2c92385c45f06761202381c70b081a1044381470b8e16104c3c052298c2217a2913c4b10ad548962c984baa3f7141c8074de188c2072424141b9837207fa59fcb3f23f5377645a840d117932a66548ba91bba2df252fc5b50b62297a52bc5b30b6a295a6c7c5150a12291a630c07b00fa0b1a3adc75b1bc231841068d8ea42f01fc90b522382fe0b0a910c17501ed482622e84832412487e0288480a43b0b4c4fe4feb80723faa8eec567035a477290dc175018e03d26d7c0231b5d485e18e8028a20315b48804b7fa42e32bc5bf81071919486605b80e8a42f2eac5c9810d19cd2eae0808103175545e619483ae864f0a6c1938296963b15942434afda2f22bf42198b1c8bbf177c1305215859e0bf2909cd811c7e0bdc70152118b26) (ReplayFast.packedGroup 6 0x822d3c5a70e6916fe2da85b10ee9169e269801489d313a439641eb83d601fc03c807d00f6020c6318c37074605343ba450198823272274c01509d214043c392b90ada169c2d985bf0bbe035c36e870f0d261c1c382874d0df1177e38e83cf0e4516fe3c391068b4f1c84384852381ae441a280c4e9002a131c266870d0f46140488380d70e49140639487a489d3005426684c109d21c34205879089d30ffc3818021867a0274010869b06ba0e5a25dc56d231512e63ae90e6887710b43b24015802a1e2c1e7879e802b005404e802106ba027401080151df20d5217cc58b0b490b1e03f807d0a01098e287905a849b040c66240bd849a40d200ac0bd002a1d220f4cca71892058469741998e7232420a8cc431a5205846504015802a0544260819920120a9413c82cb18c21cc4396824d0e661bec03c807d03d2087c10e81bd046e098431987110c9e060c17c41e98e5a09342da85710e5631343a392b90e861c642898c468333054400a858d0982169c03d807d22c21cc400e800d054a1cb407086fb0e661c4404d809500fa01ec0c180d70332323c65282b3195500560a8809b04c61cc400a82f1236100560a881e9002a0aa4388807900f613042c4909f239e04ec39a83730da1098e0a881e90e221cbc399809b0562094416682eb04c606f4163801518790b1e39981810bbe1cb2131c15101360ac417587330e5e0b3404a82470eb6499a00ac0d30e5e1ccc00a809b013a025467584c10e5a0aa41258263026a18c484f8e710c7a1d2c2df82730a2e123c25c874483df027404d843e83d3026c0a8807d00f6130484882f10b4e158c164809b013a111417887330e5e1d2c398873d0e760b3488b415189821cfc0a886390e3e082a0a8c0150136027404a84c10e7e33ac03c801d001a01f403d91b105ba430c2b185670876169c32382a7060614dc07087470e961d1439686fb0e22148c06b8c9e817b07a40f780bd02a21d24260869d013a4ae4298801f03be1d1425d82c7178912ee247848d1b650b1e2488bfa83df07bc05e420782c231120f7c095098207ba0f4c0bd02a20254260845b1caa48940f481ef848e1cfc3a441e9992a1d2495c809d0a66003400f84c121224b0c13d81cd207e0f848c640bd82a213040f480bd03de01f403d84c1040e082c8d882dd058e0c0427485630b4e1eaa103cf0d017907be04a800d00e63c5412384c1040d02f60a884c1017a12ec0f746d1987e326a25dc09b012a00340398f15040e0bc48ed8748840f46843a441ef992a003400f81cd0e5601e403e8b6f03de2db41018b7083df08141038bae817b054495c807d017a12ec368876f0f5e1dec8d88777059a07bc5e546d182a212ec05e92b9013a130436887130ef213a42988ede8e27007c22d858b22bd1b460a8801f09821b442c4871308b6457a389cedf2572027429846d182a212ec95c86d10e2613a60a892b9013a14dc00f81e109d24b12389c09d0a6e1eb43b587a90a360b4c5f446d1a572027429986d089d3124427444bb8e2612ea3adc07900fa1d6a389c4c1192a0254006801f00e63c5421081cd203d12ee05e84bb0ef502f603c807d2362087405e44bb8ede46c43bb82cd05ea005404d809d012a33ac26081e90f560aac51841e9812a005404d809d19d64ae422d84b90976163c299415182a21c4c0f487488877158c86a41e9812a0034260843b03d11c066068471183107a604d8095001a01f400f807b098201cc78a842123420bc4123879b0ac607a43c282c91d362d640e98bcd0e021c423cdc4c1012a00340398f15084216923c2c4c10b591c4e0a884c10e921a762c68095001a01cc78a8421239510ee84f9091027a3c521b2c07d00f60b9c8b041518d3a10ec0a88b750e8a1d24246849100fa007c260909103be2edc5e28365045a2eea1b2c5bb050217245c3836517851a760a887450d3a10ec0a88b75098212443a4809b003e1cfc17781df0e961cc45c48bba8d3b10ec33ac07d00f6405221dc15116ea10ec33a84e9813a14d400f81e100fe2f0403e84e9178a123427e87a8887710ec33ac4910e8910ee00e809b003e078421d80fd170d10ee00f81e10b76027404d8365087e2f0a1b2c07b173601fc5e08319004200341fc842508761a74333834906be0d941a18bbc8c8f027403f807d0f0913a65db84e91789054604d807d00f61e6c38981510ac6164c86141518c8e0544389879b09162dd404d807f00fa01ec2608675096a159c23190c304d21d1c5b38bfd07f21cea5b3c07b16ce13a46028b9f17452d9e03e807b179e2e7233ac79b013a01fc03e900a82a30544323c79b17cd05460a887130f36027404d801d098203f42c9828f0c8d05462458b7500fe01e403d8b8116ce2e545c8842506322dcc1d286730cea199c30a8351069605441f9836516ee2e4c1f58b8e96e701fc5c8807907722d9a389c79b0e9213045b9858b013a1c4c3234b9f81760fe42128f1b1cba199430881ef0f4d2dce03d807d22c2130439f8b730e961cc45c4c2cf0e652dce006801f03a601f403c8b7317962ec41038095048e499a3cdc79b0e9201f403d84c121222e2415182c50c712e262609091213e2e8404a8079001a01f400f807b03a6091c10d918522c22f345d687190e551e6e2608ba1171242443d7807f00fa2f245ee879b09d22f923cdcb8900fe)))) (q (q (ReplayFast.packedGroup 6 0x30245dbc2c90566238a5d8d28103ba06cc04b80111e2a028c0da8c1b1752301c60a813d183e0fdc3b58c0b175b3084224891e975330440bd817502fa049c60b8c090592308460f82b307e6238a3e2c0ff021201dc1ca8c1e86df025c1ec8c1904d20c541b082350696305c334817702fe181c8248fe318410d361ca83d906ae307c60c8c1b0e1a3ac493040f3848a304a032c1df0946308c9218c1b03ba09a4245809706de01940798b6506e60d34610875b180e0fe45ce8eb101d50d360be817f02e6301c04f8c0a81e7308c78a8d450086463438087c880cb308c0ee80f3180e01941fc8c2102fe05cc6058749013d01960ee80f3180e308c13481df091603ac30486070cda17b43a48b6506e60194002834c86df077c2518c232486306c0ee82690916307c1b787c501e6301c1fb80eb17471824336834e8f8b490c60d81df0946308c60f836f03ba09a4245809717461f14610817d02e6301c605809f07ee1c3478a8609008a19b48688c188f8b490c60d83f30f892e8e60f817b02fe301c61083f50f892e566118b9518252e861ae8c1a973f0fcc6f284390d3e19a23c3c787020e301c0bd8235182d1e1e3c38c0a973b0fe41a74b9b84d24a041178c10972b025c251824520fa087a5c8c09f18462d940d48cdb1f1a306c24586db208e306204fcc17013e09a45c7d2810e2308b4608409f813e30945b280a3171e303401886e500be30242f385e902f2180432d8c210e22039c1fc83f5000e306c60f84b31b2249e460c926518392e3e60b8097044e08b46098c110ec30844122409f8146025c04f8b65045e08d41148c11182e304c0d8876102f605dc6058c071812041c1728c0d00621b9413481dc85cb3c0c17290668f1713ec9114019836230440d48c0d003e00645c784b314ba1e2c60d4b8f83623044013801f00321c2460d83f918420f2480685c914a23e9c0594b8989661c225c3c22f184a088c6098a5d14a1276e0bd80fc80070dcc248800289ef4a046084465980e1dac0578c23002a09a402c81df0916164c27b8f1500e603fc1af89db028643ec1c58c1918360c541a586690c0e3d4407580e718120fe405a8c21005205e4232925d13d5276e0578f9f1e2913de2c980af1846004c0158043008a1c0460a827f182e3e7c60c8c2306ee02bc03b8b870716306c18a89db0cca196c116833518221c4c27b83b2970f308c1cb84b30ebd2e061b68b8116ea00ac0188033181a30640d490449703179c788834b091641f40f18c11051e1e8a5bac36d00c52dce542856a96e30c5c1d347ab8456433460847858a7a304a3b5c7850ed6308a3c2c7ab0f092d9e18b926494bb128c6118099012e025452e8b6513d61dba52ec099012e00c42458a5d183632e4116822f182e309425584b116ce301c1fc8b6f9f8630825b3c28f01fa2a26064920c94bb08ac60784b3094e309452ac53b184529461158c0f14aa306c52881de94ab02c460580af16ca1adc1fc8c21045a08bc60b8fef18492946013809906b928c61808fc081eb03fc08380f5180d1e461fc879083cb3c443a88e7703ca306c24584a3069e0dcc6114a2f982a3d5c6064357871a129c81d8356945b003403f8095002a30746118073071a1eb460d49eb80aa02bc05249e998220844121412182423052094c1291829279e190904293bb0a1460349db8696122c2488c0f03be004478a49d98a8e308a3d6c7a90f5a1ebe3d58c128f5b1eb407f845720ba02bc3d78c1f072a1ec62ef8c148f5f11345b5867f0c4e3dac0c847ad8f5a308422b905d183202bc7c38f15183e003c5b5867d0cce49847b38c068f5b115c82e844b07a619f4333925f07f20fcc6038c1f024e3e1a3d5c223044a08a46088c0f251e30923d4c361183201141b48c1f06be1d2403a47a586961244611475d815a2d943ae803100c51e7e0d881a9043d1e6e1808c148f2303f460341b5803e06a4606879b03620044039838d184606d41c384850e023e0c013879118221e7c0b887a3845a305a3cfcc1f1816113449b479b836a06c460881bd013202bc609821b04061e6c1c683871846121438088a88f37009c1aa479187160d5404c80728f1740348ad47878ef614fc609478598261dee7a38779860e30523bbc53f1849110609c84408ed71dac3b7c54718251dae8088c148ebf14ec612475d86da0da41b08b65183e068c60c475b850a30523a8c27f18291d361c385a68e97031c73a4749827a30523a3d07d18211d160928c148e87127c7f2473d89ae425a39cc38519bd1cd61b0836d17d91c662d887188e6711342238d568e6311346a6472f986a1d42395c9eb14ba0b34511472994422a241668a5a8e4b1c944f482d7145d1c9616982cf13b51c8e4f582d3059e2772390cd6d1752042c671471f93ce0b5c516471d821604440898c848e3316cc2da8a548e270ef41db8c1c8e23041c075470f878e490c259802706b91c361fb80ea8e130f1c1ae4707a0fa3e3410f4705800e0d2237dd1dd039d1a7637d869c8e070b3c16989d88df71bec0c4818510751bee47a818310891a763e387bf030e1ec2323c2d3240918e65288a0d059a29ea0a7c8b31d5e23da05dc0bb0bea17c42fb86050c1e189c7a88f71029d177e057813d00ed169e02280728043141c8d14015802a00843af44e980f60a849178638804313a426085a7083a) (q (ReplayFast.packedGroup 6 0x46ac15e8c09000a3b34606903d0a6614c40188c210b8a09b40658c07076a041c60e8f6d24521e9a136c48b0ad609b43a18c1b184633bc2788c1c800b303c1188c17052208cc61280051a6e3082002cc0f045630441198c2509ea30742728231182e0bbc15e8c09056208946098019003a0a444f58b65002e41cc60580b5004a10943d386130c2e17ac33b83ab0752001418c905d183636448cb8c1f06be0192177cc0f044a304c00c801d052227ac5b28231182e005c8398c0b014a08ac6088233184a009401181ff03f208fc17582ef04ae172423285271842032c3848c072492306a148cc0f045630441128c130462305c1198c25016a008c00c83c9184210dc24c82f31e1e0bbc0ff826904ae302c17a830109e6112c90782911f1e301a24cc233184a0f0c60e83c718360c641e48c21002e08ac6088225182608c460b80b5004a003c00e82b123560af460484250f4e184c30b86670cee0eac86284e518323b3460681a70bb200c45b284570f521e9221bc233184a0f0c60e83c718360c641e48c21045630441128c130462305c05a80230b7614ac0fd81ff04220ac415e8c0d1812069c21287a70c26185c2ec864b006210dc5b2844b0d3d11962e284f30ad510e6013835d24f21c241ac8c1d184a0f146108a5506be0e241c68385183e2d9460c905d088e00cc6ca439b84aa45bc8bd40e3845a30442f38f1101c6001c1188227181e304c1cd8b6520fa122c2598f7718350e6e0d8907d2502128c2324357820e05ac1ab85e71e2218040738007046a30943878c1b1eee08b4245874686af3c2460c832100c20d7c1b683811836308c253835882d70014000803101ce30343048f8d0cda122c7bb8c1b096605aa02bc44b183614ec6118395183e14845cf405380fe00641e089eb00fe0f0402b8c2506ae302c60d8c1900322d941cd84390916124c6078f8d1f0642e4029907d03c6077c608802314a21e2c85e8c0688730c5436d8107180e2e046ef43579836306400c876b01622d947c18c0f09261b6c07f87790341015e1e08c1b183200644f5839b00ae1dec605405780320f044f58b6506ae122c36d80ff020e301c02b8f67250e003c01280cb093248421abd0cd1fde1e8c60841b3878e00644f5800d002a1b0461140658226018201ecff1007a308c00986c10f5d00f67f8832306363064189871306ee1fc43a483770ed6302c60f844d07a619f432e803d181a3eec3b7401980ca2d940d9835f0032303c04b8225182630542ef8c1f0b4e0dd460c40658366019460d80a306fe0de41ab8c1e85cb0e2c75441b38e1a302c1728b650eb6305c0bd817702fe301c8248c2108961e1421c8c1f07ea06cc074443985ca2d943a482e516ca019460d838b08711e160328c1b0032303c0849283183e0e2c2ef822518250dbe009807085cb1c346058019181e2d0c5a2878518460b946108231044a112c60b836f00ce17b431381910a823a123c2c70d1816019460d8019181e028c3c28c25094235fc60c82310456305c608817f06de43346108f090e26112c7fc47858032377a34fc76b1815194e0d5821103f5019600c8c0f00ca301c0bd820284130d8480240658032303c03283f90412308221cc09700ed01963c2870d18161d6c60b817f1842112c35b8b6500ca307c00c8c0f014608cc1158225184a3044609865306be0e441a78c190cd2199c34f867d08720f4c2dd925b0e25194e3868c0b0d6e2d9403286528f0b1c3460586b716ca0064607848b0922124c6118c250f5a1eac60e475b803208c4607470d80321c3460740658032303c0328c0b0e1b05c4101406587ee0da4226810900ca06ce3048691082901960848019181e1c3403281b28ca71ec460f461d81fe01da1b7c17102f6302c0838c0686af364460c434d836e07fa172c019181e08260bf82038462305a0d9c26f182d01960bd817702fe301c82490b11841006600c817b182e2e3c3ad80198032301c04b876b181601943e281b280cb019461141b58ea2305a032c0650ebd06ce5d4826900ca309460380970366306c1b7848b03be0044013834d00e506ce05181b5013f129c0ef401980ca30946038b650f0e006404f4065980e06cc0ef81dd00ca490c25182691836080c5b28107181605b40b981712092308460b82091fc5080e61184650edd06ce04b801103663c543a48356836706cc00c8c06836706a40d88c110366025c605816d02e230241648c17182a0acc7458c11181a304c10d820311390826304866d041206c4388420983be490c24584a31836308c1b98b9c813f302c0b88c17013e01940b5c2351849027e6058171182e05b46048b43168a06cc0d481b1181a304416482b30f7a065441c88dd02d6187c30e85b90ca6082444e9129043500665b2810705ca309403281a9181a00c402f85e70c02006460b809f044e2e5200cc1770032412407442e596ca041c3c28031181a08a41178b9118260b9460847858f0e2e6c3728c09046a05dc60b435781fe2ea43b580a3028609ec1438bad036a07140328357184a308c2328784975b1dac0a18c1f01fe301c6058c1b07ee2eb460d8ba9050e09ec13f8179176206c483e8eeb00ca122c2318c2506de12d25d8c1791812305c5db8c109753028c04b81dd250200440d981b518223c5460d8ba9180e305409e8c1f07ee2ec40bf8179182e) (ReplayFast.packedGroup 6 0x202c0c29076886f46541ab850307ce0ffc21b8ae909a20ffc877443786e647f46f943738982132c240845b15d90d5e1e5893e85e322141e7889485df206c4f2429389fe0f0c614428795fa2cda03ac04300e90a0e286927085031414842427fa29a40cc16d80c720fa0a7a13dc4210b1a16aa13cc5531cf509d62bc8af48407430495241e5804a004c07041d980fe0f0483641c795f210cc58c41b382da393a0d8c1791f8d069e66381a7191204445c641a7821604145be416b8e6a0de45fa4129968e2d248534121976a1c8207ac24b0ead03ce2af8f4c81c7145c92a405787ae3bc201ec27507ea1aea015c1f509fd00662b3855f052d00160208de2800714bc29a83c309fd000600282690006303c00c8c0700023c0c6068b8709ed001601e8057000202cc0018c0f0032301c00080e3182e00146088b87145d00160718c170006303c00c8c07007a2d9402b8c0b020e00140d88e7518121b940158031181a08440e640e38006303c00c8c07007a2d9402b8c0b020e08d40b58c2500be179c07190948007305400c8c07007a2d9402b8c0b020e03cc60680310462305c1128c13060208ac6088005000603d413486e505dd03d615482ab0b460502001c019180e00f45b280571816041c00080f3181a3db42f48629044a304c1188c170602090c10081a70062071c1198c2518460e043808003146247c41558c210b8a473c225890280070064603803d16ca015c6058107000203cc6068f6d0bce18ac1188c17013209a4141827903b2000c190848b174103ce1188c17044a304c180822b13d1015e00080b11826089c60b8223182208a46128225181e0064603803d16ca015c60d80f30bce07941fc8293184103ce00080b11826015c60d8227182e0894607875d145d015e1138c17044630441148c25044a303c3a88e768033001400c80f70252001400c80fd01ee000401e8b6501e6304c0588c0b029209ec140805681e700f4002801901ee000411b8121016503b61af8ea880b7048c07b40018002016c1128c0e80b7000411b805b0ede308a02dc00100b6128c3bb405b80020a1c0ef40019826091c02d82450002308c38384a3184a00f45b2822f18224a043bd827e813f11b426f405b981e1e6c10140598a32253a000c03d16ca001400c80150002122c02c8c0f06ae3e34606803100b6306c2468373184a018c1e183c90bce30746108f1124be30541fc89dd0f21016e01e809f16c9016600080150032123c2488c2500b6306a000cc1500023d8402c80578406303a000c75f002a00f45b28019014a0e041e383c3183630747bc866b0cda17742f7800119de00c46068f8d181e08c41158057182e30442959067057a0aec7664001802a00f45b283c3183a0f1c60d8f790cda17bc33585dd079230841c0852d00ae303c2588063007a2d940028001006600c460c8c0d1e0606a44f38269051a03b202bc03d16ca001400c82310006019c60b826901ea0bc41828c0a807b00f42458499086e015c609403d807a308c23281b3183600f461180f3181e12443b780578366306c02b8c25007a308c00a876b1816015400c8439048e029460e82f506d60f2418c8c210696112c33486670c4e19f40c883d301fe4174253c0451e2903ce01e8c2303be12643cf854701e5126601e8c2308cb02bc3b7444580863d6a0d9c057184a06cc6098437807a276202bca55007b00f43d74053871a129c81d835a807b1dac6058a2d00a6309401e8c1480a71dac6058019036610e460d87ad183900f601e845718321dac605838d1836015c3d68c2100a6307201ec457183202bc21b8c070c3a177c60f844507ee0fd460d803d1841111660f83750ed6302c2268a9e88730f0c4f54437800a00643a280f6876b0d847e642878362088c608409f850e0f1c6128a550872027a143c28700321e5a1abc0191f060a1e0f180b104ff302c60a827b84d20a1413f828704f6301c1ab8c168757117424343a986361ce2177ce7518110a4e1e485c91f4d0a3e1e08ea084db13d40ff41e18786493a0dac2f51f81033e04c8354802f0b0c0ff4005804600140ee81b5184a033c60d8017000a02d400c826904ae078424584a30a4e14a41488c230196301c2228c211fc61824336836b17390786002802303bd06d6002802303ba08d40f08c16819f001406781b5000a009411a8b89184907863a88004819f001401181dc802f001401181dd000a005c61282350369005e00280b5004609b41e383c90786306c6108c1d002e078413480cf051e301c1fc8fe31d62497a147c023000a005c0f080c701960a4c1478c17248a1c42067c36d0f522d9200bc26d078e306c1e18c1d06320f246108005016a00940078017003a122c2518c2306d60d2c332861105de0ac48d587a70522033c60442ef84da14b424583c3183a0f2461083c71836001405a8023003207fc608822d182e0bcc7c2826901db03b4603426d800a005c00e80230032029413681ff182208b460b81df14ba28ba136c01d002e0014012800f004646ac13681df052312ac913426d804a007400b800f23560ac400280b50046006406580cf180e0ed46048c1d04da122c2598c1b05862ecc5b7426d83c214dc1738eeb22c1001605a8025001e005c00e8019181e08cc11882250456309460b8c1318220a4483980a513d6302c5b282ef0562))) (q (q (ReplayFast.packedGroup 6 0x32b4720434f84d203ae1fb80eb0c1219b41b4834e865301fc2b5832910cd2a6e2b58a4b878245e2506c4f9141903a65d180e8937b0fd422389bd160e292c8ff8b0887f715e41fd4a8d87720f4c7a28088906708f44194a6b94d60fe41fa8e3694d738e41fb8e3e94bb15941f74a558f0e0fba528cce1089a33f2506d0f90439270e2fc83d30cfa199c1a58d1318561bb468d47278086074c22d8d748a6f1c9c29b83bd185912b67c68a0d035212b425184ab1ae912b64e180530959270e78180431f1a06a44e145f98bea17e4333868106960f4c68e844d19c9270e4e181d2895b3e3450681a9095a35d251dc3dd0ad528c65ae8cc0945f06a472a81d2945b00d40b09054941b010c0d4833d03a527ae02181d293d30a1478149e79b1235e42498d5c93cb16cc95549dd8b6219ba4ecc02b07863a3a126c24d17ad272e0fa821c9387135c72a49b9841221b667980d88f3f01f475147918f3e1e44436499b939610d44de489d886210bc553489598721662442c2dd058121c614f82a11ecd21be2238e6290cf015402090e890cb45d4463485b9c6249ac6e1405f805e043402f48598fe62ad420287fa90af07d492a48318fe6205c552840f160d20be1f983f51a15206629684be8ffb16cc2da899a8fd715bc3b347c582f20562321c2cd0c861e6a3dec56d21351ec63238a3a8f5f02b47cb47ad89ae42623d5c86901ae1faa3d4c10916ed1e9e286850b15d11e9628188c2803b007407047a38a161434521464d829a479c326479f90b21e463c8887105ae216a05ec0d701791e6e16692888f2f133431b4791859e0b34432478b830e4852394c5670c9502f60c180bc8e4b142c48946f99392215c0c389a28d8b121c1c284828d77142c4014699846208b46d646898f6621bc0c488768d0b1c9439444e78ac615a41a644998192276a232c2d70d750a1e20e8ea9232e159c27c828687f715ec2ba8a0c850f1e4420e841f0f1603fc143849907fe1194124834505e20f5c2bc856d0b6610d41fd86850d121a5436286f52126139c8bf449987fe119424c8a9f079a2b0a24cc49907a22a9a24cc3d10d322a32232c4650f362c12232c3450af20f5c2328ab30f2e2cd2232c3d70af210bc1fd86890daa1bd42cc84650a761612143c287157a0f44599428787fe0d1424c828709320ffc1a2842f0f3e1be41e88a988f3f15fc178449989322c1a3cdc3d11545126655283cb15950a1e143849915be15fc37c4797886a0fec34491208df30f5c8ac86f88f2310743c891f915511e461e883cd159d1e2e20e8355078a0d648cb87948f0f037406f8028892b143c8e2427f8986125212bc25704fd16162bf85848f0b163493e4713876e2dc2152c41d0e2509ee152827a800b04cc002443980fe10e202dc16f00b517262e48c3a8ef7046493d44b788c612da3bcc11924fd018e0168062820b0414931475f87e6379216fc2a105bd1ad62cb875e8a0b141435a47778ae237ba0ebc50303ad1dbe2b68e8c8ed715fc76946af8ae21aba3b1c10517551d7e2ba8b3e8ebb2a74556843315511d6e0e78f6503a51d5e0548d5a8ea30edc22590c51dd23e0239ac4f51d9505ae0b583690e6905ae0b5837506fe2faa0b5c16b1c891d262af856709611d1e20f904c8e8b11b426e47399e6e428a390c39f1fb60e7238bc66d07691c4e06f833f07dd06ee0ed81ba84a3094469d47118b22464412982e705311c3e0a691d28e1b41642cd47018a1e176a306c60d0d151b9626c8e9e8d63135439f46a58a061d8a0d7c1af08f6351a34fd1451a661b32343c52716ad1256229857d24e6125233bc53509f119ae96081c489670394259466183ee06ea325d0b7053518ae6ac8ced020e2ee2314c0d7237918762c487168ab7156c2e746178af618462b68f3c8c170b742ad91a48bbf00e41998661010d15662b886c30b721ac431d855908e9177620190a28bb30b3c2e045ab821e2fe22cec4a303c5156e18583091c12173215bc6ef0c8a1a542ad82b68a6f1c9c68a452f805a421c7bc452d838a0d52222c2110889148622483f306924acc20a44f78b1e173a278c2eb0b9d134616682d714d5132e2ed855308e510de0fa92bd22790dce288850716790d5e7ec8ef2818303040ab42f186e60bc458a82f1159a106c58483cb154d0bc61b982f107d20ffc21e835715ae2bcc57083d7083e10bc4058185086e281476a86870d4a49d221bcae1101606144dc80d7196206741518cc886af10dc1b982f106ae132c1d184f115822cdc20e84d1106113c620d841f156e1ff4268c42f030a409a265d1e5164d12ce06b81150c16320a258c1c506b1126659b841f105110de1b98b3515e22d0420d83cb157d0dce1788373166a2c9424c8437105d126659a841d08cb0f4455f4437830a10dc35286cf1cdd10de1ff927516250dce178843708ca47f41ff859d1d0611941f483e706e6202c0c28ad707fe1b3436a86190d4e3bd4212816701ae26e21b9cad707fe107454d843d159a15e421783d706e6166436686cb0daa1a5434186a71e9e0fec93a815d06c2333a1b9c4d106e62ba2232c3a3126910de178843708ca141c1ff8499156e107441485231395126621b83ff09322ab46e48aa6893346541788437093211942b6841d101a207c43388188933119428383ff23f6148c4e1446595ae2b8454d841d159a) (ReplayFast.packedGroup 6 0x26a43fa80d70f79150e1708b4f0612145c57e435794e61732140ca9305fa15bc42c887b21fe1ecc33786cd247a21d20c1c8ef0dc60d5c140909f09be130429b818310b22a4c482856f119a16e42ed863b116a320c8a980d311422ab448484550ece0cbc1f786af11fd0d5e17e80eb1216142c42c86110af223fa17fc50b10b227bc30842fd95262ae4075885915ae1842140c18305fe24142b78a9306ae1f0417e8281080a23fa1abc877079e21ca17fc6e30a860d5c41882fe8a870d5c0ce90ff0d12259437443578ff6150a0c1c8ef14ce060c29b883d11be0d5c55789f3030e190c0a68aaa86af142c2b788590dba3c94466879b029a24020c1c905107a237c285856f0f82240442c818306ae035c45a4a9d8fc248fc4c547ab8f5646f2533c90b1542299c266850b0ade216488d86110a9e15e451a8a9f153a111c3874a6790ee21d42018a6695432ae45578b730a85259643d87b3082221da3fdcab922662aba374c4e31b050a060c1850b0ade21642ed866f0dd23b6432782cb215e3b7c87a89650a2e34c4559828103ce463c4f88c8713550bfe285856f10b2446c33787fb156a193c0c1914b044e0bfa533c56f10b2446c43d454390b22ae443c8aaf1542299c0c38579201e150c7ac46e387fe2e1c20f890511de20f42b7850b05fb216437182fd0d4e0b2c87a842d246a240a5c3c3ff01d6299c485850b15e9299e42c8ab914ce21e4557859f030e1b5c88790ee85fb2164337864f0d3a0bf2549c50d0a162a4a5c2cb85170e35540858cdc970f2e145d24b819a2e0edc69040b381662cfa5becb7d07720edc6354b7d9c260ef46364b778b9e46bc2e646af87aa1aba1fec58707f92dce2018aa096df4b0429648198aca15a440c4b6585ba46948ec85cc8f3f43940ab825b1dad1cde39b879e869f1cdc1a747278e6e1c9a305c7370c15295639b8a548f0f1cdc3c34b498e6e46a22adc7370ab5076639b81d8968f1cdc8384b458e6e48425a1c7371e85075639b81d496831cdc9204b3f8e6e48da59bc737242d2cd639b920696671cdc8d54b278e6e46ca592c7371b692c6639b900c814b1cdc05240298e6e00a2542c73715092c560c390ae8e7310bc39c4b079d5212fa57ec237205d2bd642c90ee887710ec3874af388c648aa56bc57915412b2e2b091791496404a560c4e109052af62b582718e6e09c2556c52724a52a9e0cf911090b316cc480483190b220c2071c1e701c52a96293879495470af40ac4a8987f226e2535ca8901ed294628190ee884f0edc2134a339a9e112c6d24a318b6618421fec0e504960ff2517cba719c2042c6b34a0d8a62172a4eac4c713a927a67218dcd092238f24eac5770a06146438649c38b66176a4deca6b1a1d266e201873890db141c87748678a4e448a3a3ca6b1a1911ce22984c308e5056e0ad80c7207205d48b1460b85ba46c43054727a46e156a38bc5770af6235a376c3d1079e28ca2d1cd930b4636722fcc4db0836169229bc58d0e8d133e23081a9090512b61dc8f7c895701040394199a2fa22f20a8c1510331128e29d85471c0d12760a689d4869f01ec882415182a2058c0ae8c32865346dc4cd89c4863f229420388a0851b31cc0b18d7081d703ac26690c881d7133c48540cf889a361a02ac31b070e033a029c043035212b403980991f1a01540298fe10e4d015602a8043035212b40ee8073012a3e342c980eb0956128c0e98b730e16481a144c3bd00720d8418a83b5255a0cd2075c4ad00ea06a40ee82691f761ebc3cc80eb1e5e0804144828d065232b40938e37044e3802146c28d045231ec72b8d7b16ba04cc66a428d9c023594633813314610a262568fbb01d6010c0398f8d00aa06a40ee8a2f093a3cbc26085930132025c3cc81bd07fe0a347cd84d5063e2834144843f0ba60d3c11a82291bf50d3e4de8e5a8653347c1148cfa851b0ffc2568fbb01d6010c0398f8d00aa02540d481dd145e127479785930f320c7c506828916e60a3468f82351a150a260d484ad03ba3e342c987af00ea32b47ab82890652050a18fc09504a62dca075cf2f008612b47c6807503520774517848b01fe09a43d7831f01d60d3c29b8d850266074c659847f016e35dc2fc80e68a6f12b43cc8075008606a40ee82011f1a122c29b8131026638aa29bc26903a611fc29b8b5d1f4231dc2fcc7170c1114de0008cd110da0ed21a7c0ff069d03ae18f84ad1f1a01d40d481dd091603fc13480eb063e12b403a81a903ba08041348fbb0f5e1e642fc8043095a01cc04a81a900aa3e340ee8a2f093a164c29b45f9845208d462e8d611bfa2d740998cbe863f12b403a8fbb0bf208d4114831f0dda32b40938dfc8ddb010c25680731f1a015404a81a903ba28bc24e85931f7633dc29bca851cc10c7e2fc8229046a010c25680731f1a01d404a81a903ba28bc100849d0b26122c7dd87af0f320ffc3768cf714a23d5c1448e6106d2050c433832906260c7c29b89c28ddb08a411a84ad00ea03fc7dd87af0f3232b408c8c5d1ac232fc226803502c612a22fcc4ad1f7617e467f89e91bf117e625680750402089c55285f9195a27a470745f99546010c25680731f1a01d404a81a903ba28bc24e859309161ebc3cc8c311a220da47ab82891cc2050c433832906260c7c69185370bf21bb468c4aa5824e04f46844aa39a4e)) (q (ReplayFast.packedGroup 6 0x320c06982d1111e1b3c2b689c30c2e0f2c58d488f883a28921e5c3cb10b10b464f98a6315ca15ec2f2859b0d9e15b44e1888f0af617942cd86170dae19548dd82d11dcd298e4f9857b14e214342f28a7f0c2129463cc8bb8946b06f495a44eb8eae08821d1c3a309d513be203896889d713ac11784ee944f141c4ad4a25867a2c741f749f78f32115c110455d87ae15723cdc2cd0f36057495349c18b6227024f8c5030cdd1f963f289f713e22054201882493ef27c4208840b160a1f964f989f70b6217943f285790a0618424fbc9f113e610442058a068fa3142428387d093e717942d885030c2d27c64e888d913a21f344e885e50af6166436686331186321c42449e18ada176a411c823079e20124e8c5e5059316c45284017802e0b224e0c5090cdd2136283884c92bf363c4af49ad8ae24afa13cc54b04f126a60bb8aa288e7142c23949a789b603ca273c2bb09cd12661458498807b15fc01e49958ae23cea15fc2bd057d1e262d8878885270a4c27d44cb8ade132a13cc5b704f103d62bd80f48a5f0ee4297455d8ae215724c8d1b124dd1d4e2da875292a342bc4a8498b9c320d8471048198ac220624b8c5e50c21259e52f90ee92cb0b741ab4915a3da47ba485c0fb1e0e05bc185470f87ae10d43874851828e21444ed48ef8af623422f2c5e51186140c2d888bd201e22e22f2c4c701d6148c260890b11de21742f2490b91de491c07548ef899a2b944a189370b62191a27bc2dd09ed179619e88ef0bca235a477c5b30b622c822f2c56d0b72092c31d85e504c1237e2bc857b1411228628d8b3a90a3052405f8146905b35bc6258d691ad62a2467147fb8af615dc50f472ba2922caa391c7230e5513162628810840f324c54582071a551f2e2bd8990838f071c21891188f672cc4208882c8f3f0d4c21f46e78b5e16c4512402182960082075c0eb10d10126024821881d7134c07584c108b6120c0de91b50f3e1b9a3d8c0a904391e7e3d98b788e1705e43cf46e78a46233234ec5030a1e259a075c59701d5148e26085230f96164434e8d43067a1c2a34ec7cb0a46165c26087b10ff60cf492384810aca240416582e111420abc32588ef07de0ffc34e86e68e1721a422d801509821c2c42847b18a461ec43fdc523002a1304434845b0ff51f0623e87c0907b237c19e883d10d124262bc857713811c263848fff0b95241e92a8ffb120b14ac1d748718b220a5c43887648edf05f414f46e78dce1dba480c59106ad23be263885c90630cec41845e5837a12222c2c5e50b09237e260848890f7143c286897090bb140c2868aea8f97217443485230f621f2c43d8411237123161e7891490f7217429184c110d20cf46a1887b0a06465435a91728fc3131c460464b8abe159c2b2864b017e03dc0bd87e08f97131c3e548a1898e23e243dc4c7129121e6185887581620912434c4d3120d217629192470a46116c00a84c10ff71fec6f084810e1620c2428d19903b620c4240483d88b61304241483188b60d0437e47fb8a46130484c845b090201442c981cd1dfe133c8cc47f981321c82321d2210c851fd65a184808f630cf420e87b08fc311840ef80188fb303c45a147c187c215aa3d9c8ff0806240a024c04904391ec6260870b002a12042b2846114a90a6e2b3855f05351eae2178b3085370a6c26781de833f0264051819e8ecf48d48a78ee68eab4604559420384a60b6c8a69033223e080a39cc14d00411bf65428b448dd305fc0524523899a148a371c76507922d3a361c3c901490a6612982db05324532357c50f047a12ea34fc50d1385187e910829e8a8310cc2b685408a4724dc42381ef0b2e03ac46286af2066187c34f82a10a45187e287861f03ea22a2357c8f7030e2484140892c8d3f1a7c291c5230f911a7e20e892108062d7c80745238822148a2a0cfb30a8219ba344c5af1df9191e80789208c8702fc2804629817e0a6a0f7c937108e23a449081ef1259187e28189428c3b040453142b785ae48c4218814d056d156e3ae8431086a2a7a2a1c4310db112e621884b889a3142c93844b38966278425984d1144d14a62948c97077e2d5a259c7b1059a191c4fb443b960e2d5a214d11f053d0bfe2b78d2c85470124054830c8503100c39c42518ada1a7a0f7c14d1bd9060e0c284050965059e0c182810c3a1f040c182810c3a059c549883d085207bc151856f10b2094416590f5085a240c2b782fe84a3216436e85b90c7a18ec1288c87134d10a60c182810c3a059c549883d03de16248d2842d0ade187442c890305ff06142dc8f750c76321c3ec42a390b21eac4ca41ef90b21fe431489ac82cf060c140858915260bfc2b7842902ce0a8c170876503de156a0b3c61d10b21f844f8898b030a035c2dc861f02ce052c21d89d1237e3b1a21dc0d710b2420a214c8590e36214443b885d05463bb41708765169e1cfc5a483ff085a145c26088690dfa43840c085e10eaa0c3a17fca9303060a0430e885910f21fe44f98aaf135a061477687650ae20ffc21686fc85030a0448542fd85c210a2140c18305020bf428588590ade1b0c2f082ff0542150a214c5910542156a140c2fd03062a4c140890b099a21642b785b90c761b7434986110a9e15cc2bd85790c8610ec51a91a5085a0bfc8c9842885ff133417f443b90b210ec54e464390b2) (ReplayFast.packedGroup 6 0x257e418912a92a716fc87741bb84aa06ea214c95501ea165c2148901843226dc58f4429885203d442482e1061121262cb895512e610a407a883d172a2eaa214c95501ea10a4242c2e1120110a607a859709c225544b982a1107a2bd4242842912e6259a214c25305b645343eb8428890b157c2428423245a3c0435c47d192a621244af923b0fa1245e2848515122d26de56089b69757297c35a8df2972b0b6c8bb8ac18abe2b0258fc4e11bc207fa14dc29b090526de81981f105b6094c0ef8ba0880f101c584495587560cec95c80f5068211745d1886787c62d1242cc45d1642219a427c93b079e245a426c5030a1a291a424c84d109d1f6e3ed86108a8b140c2a247cd8a06143444142a58a1e14344aa40f581ea0ffc42c833d176a0eac41e87170b361b345d58bb3054a18cc19e84870aca45aa164c2c9118503d642c833d075620f42cf86cd17562ecc07a82a5919e26b446c40f5907a216419e83ab176a167c3668bab176618cc5d884870aca117c23082a50f9a08dc07a42a5854a2e5452a40f5976603d44ea88c48f9b325452a8b1f136e03d642480f50f992ece1e788b6976320f442c833d07562ec45d94bb589ae46325d9c56d0b3e1b3444d89c111b12ec642c833d075620f45d84a55883a29525d8c57b12e618445d6c5b3126316c44984bab917a24444d6893a937702bc1104859907a2a8c42c88fd0a1a26ea4b6c50d0a1e25b24ddd0ef0c2e29e242ac9bb029a215245ac8b7079a22d25d4c5030a1a2a5c2068adc963f140c2868b1e972314344e949dd93ba1b3258fc8c31106280c643880695e315b433791010b622bc2448cab7079a2b8240fcdf3220216cc2aa8891138e2c7c925881e832f06540cb8b90852707d414944b385de12cc1a38722974f05240a2816f01f9050e2d380ad0285258e2a590dc89df143c28684ef12c52e8e86983ab0b2e2c125d0c42905851f5e83e91c88fa31f443eb448589c21212513c1fb06020b024acc50312b1257e4af8d8f144d2e7e202918692b7143c286895a9737025403986b903d52e6603e8079012a4b225cac07d15ad2e4e293925497234ae45b94b8f9f7e3e9410e4b8d877a0edc62c4b89836243da3e1c3cf0f8510ee231843a970f130425b862296eb228c1e788a696e714ac0524b1d8b1e149c55285cd163a3f723cfc50d15b112d62c787950b9a12d40bf879e96bf118c2c7852716ae1a1c74384be96af149c5a4d28125451c9628687249647163c2938687154a17341e082e3087d23be2bc88ee8d7f15b435f4b2189ae1d3a58ec3c10d0d115622a845912812c1619e84e092bb16cc2da895c816702cc18648258982350c2f2440b960a102c4124b118a1e14344514a9b8b1e118c5528a9b0d0d2c1e28791d495fb47dc3904aeb886a1b82559c907063a3fea2e5c7590b9505660ac817702f2173a4f6c9ed147d0eb61d68a938a5613e2482cad709fe13ec00989048fe32a4c3f8403180622dd2555c3af25222aca3c7c407081a1e3a53bca770585283621f8a0c943f153455a481b898e287a38fc81b0e061c7a543c56f25512966111854882f7486c8e3817b058528a68148fd309f1278e02280708fab143c28587d4859f0b3c16b82d314510b3e4e982cf13c528ae71a837506d238ca3c0c1c50142477a247c1c70a3241d43c0448d891e12346e3432d8ac2157c196481b94b22a1c1668a1c8c73026429a42ef8c720bbc16b881b14551b862d786e0838f071c5554aa78132028c5534ad7a23a086254cce6915312ae6286850b15cd1aee28686ba956b15bc89b4ab38a561742450c519114125be287850d0a1625ba0e3c1c7164610bc5884aab838e2cc23bec3c10b950e0603f807916fa1df2126c24d1a010bce04b82f286fb2aac1be8380955b30a433b4aab87020dd41bf8bf095470f441e68910954341445c94a9f88b6192a1c0c38106ee0de46004a9995320f3c55a47f18fe20f3c3fb4a9d82e20bca53bd22105291e0e53b878295270f441e6880095173aa48348fec8eff4a042ce925486f71dfc5dc410b9b7e042c676436786f60d9a544ca89091e12447114a899b7612346e24a7f9c320ef463949db9c0a08946ed47839c3a0db45ef477f86da36ea3b8c15f1731000e00184fa8e9f3aa42508fec8e372fbc1b08bf684e313ec27e807f04e10e06725838117d907ae3c1877d0ee21d3c38d81eb0efd046e4ed811a84df382c682826f1b812146428830a9427340c7138c6f1c3a2a2470a475d8d723d4a296c1c5014214b22adc55b0eba227455b4001805e00b400049f3a416284a004c9f3001129de1bf836917b5299e2b483ee8947128c732853f1c09298e1bf8be094370fe47114a1397c60db47104a0b9ffa41a48aa436786ce38524f9d08d17b10d9e5ef83671c3927b651e842f1481275e2bb857914ed218e2bc84031be515162868a0285a3151416889ed10c6286c50581870502284a3f2cf3313ad15162f282d10fca15144fe840313f115162d885070a891f962f282d10b6243bc28388ce8a8b15b42ed86cf0b3615e48d383cf13f1132e2cd86cd0d9e1ab426543cb80fa01e483d42d185a2298c4f9857b0bca14344418add0a8a3d02168c7e50bca27cc46192b5037a15ec2cd86cd0c66320c06982d1111e0f2c512cadd07a22a5a1e5c7e50bca27cc46192b5037a15ec2cd86cd0c66))))) (q (q (q (ReplayFast.packedGroup 6 0x16c4325c8ef0c2113be3928bad0c2d13460fa8d3121bd0e6e00c839b09a23bec5ba44d192de09e45d98198882322bc2bd8a3111750e6e00c8373926e0afe1e78912852f1d945a7859120660afc8a641db852e133400c829706ca00642cb81db052e17941b98523126e23a442388d5056e24b21b9d2b700262514231839a852f104414b80191236465449f837309dd104620882970a161344323c8ed0b6a24fc277c8631251134620581da88230a5c0ed8019165a1e9c2058a5b0b6a218c587429780320a5c2688f350d9a1a54938879f0a1a21fc5218ad1249a2b12205c1f5256e003c009839b0ace44ec80c429783b6134414b439b805627641d742978aea16bc30880190f3e2b9489790a1052e44221c0d10d0c210bce20584030822205214fc2f306190a5e165851722d9076e0ed829f052e0e042918efb11590e0614b88c684f309e450f8610853f00644a382978032076c291829683b700640ed829f06cb13344a3429f899a16bc2b6896f0b7218ec323829e85e3200c43f8b9f1589076e00c856d12de440c0ed429f833227248a88a16852f25bc93841db915a251c77d88c681eb4b043d0401980320a5c0ed8b9908b6121c07a910b0676219a0fec0090701076e14b845b090e03d414b845b0f5a0bc41cd81db03fa06ec38c8973107a20c430885790e75076e14b845b090e03d41b282e7052e094c2c9883103b60a7c88f919087371eb486992b90756149c418874f07350bc641e84ef12e6192c17886a48c9720f42778973232a43ba277c0f5052e116c41e92b9075620c412a81db0cc2295c32584ef0d4b1844938869d8af224a2325c29708b603d41d592b9106209540ed866114ae20f458890ee8c8314344ba461f9d6e1cda247c2530c3e0b0a178c5af0b6247d214bcba305e2174c14b883d091d174e2d985b1226a46ea247c6110af215dc49142f1907a167c14b8ba30ada123c36789dd13860f3c58d429797460bc414b4489958e100c56d4297974620f42cf80f5052e164400c850d0a06122225fc59104a60b9c5d087d70e21123e56990ee89131b5c32a86d50d4e2b74538876711050a5e41e8ba3052e1ad417891950c210bc61ff801901ea165c4b98ba9067a121c5cc856508c2117c52a83ef055e192a14bcba3107a167c3668489097e2bc419e80190b2e20f42cf86cb1ce203d44b98487173215942b3855f08c2117c52a82af153e0fbc0ef82f1052e0b2c375848f0c8112fe5d186b50a1a46548b94489974620f42cf86cd09122bc42818a2489132e8c41e859f0d9a15b424492bf079a2afa244c50d21e110a68968754880f03fc916434d8b6626020f5c5030a1a2b2203ec4f91496174a00cc0190f5a12fc00c833d01ea10a416d895500fa0c0420384870912401c2b285670abe0d340f5440792aa03d421482db05c220f4203407d92aa006419e80f508520b6c170883d00fa101a25fc01901ea0a8420e833d111e121c06f80dd0ace157c23084bf0f0204641cc44bf8aca1ca2214c01912aa03d419e8bb5091212fc48b842900320cf434e83ff176a255407a883d0d4a101c243823f0aca11841f790172465101e20386cd22e11a96129914d0fae1cf2214c0f500320cf45da8955090a006419e869d01ea1a945da883d08521b342cd8f350aee1eca352c33d09122ed415084be8d3b006419e8bb512aa03d42428019067a2ed407a869d12aa006441e86fd067a2ed42cf86cd085208dc07a8707090e08fc24490070aca159c2af8461174248cc80b83ef0d6a0bc440f86b50f4a080c352884d0a1a48ec44147078dfa20f42cf86cd0852255407a8f730fa2094c8a68a270046055a214c019067a2ed407a878f0e0e10a23c7c019067a2554203807d80fa0862203ca5f0ada101a383c33d176a094c8a687d724421c1a39ed11f0e0f0a7c2af84868dfb006419e8bb501ea0a8434ec489097f26dc2434295a066453483e82948853094c819907d14ed101e4b9866e8407140c286880683d70c9c0078ad68373121c1c7848280fb121c23081fe803303d400c86e3169e255403e853108b6259c37187651ee610fa03ec0f50406006417086e30eca1fcc1508ea1061d006603e820312aa03d42cb81eb047e44ac6ad895f03721c1c27082db0906006415087f285bf1034209882883d7080c4aa829b085220f4938407d92aa03d42cb81eb04320884480909900fa116c39e910b0676356c37e90f9097d07ae10181eb0fe50a6e8cf8407156d07ae07a89550406165c16f82a1053607ac4a9912a8537165c07a83ff09c212241a0829a83d71e3c0f5429ba2561384780848305362e6c3ec44299306103434e42df85be0a84129914d172a39b481f41b9843e257c27081b8840710a44aa80f51092116c1018967847e121c6ad895f843e01f422d84870b26442c19d86fd24660f8c0db42039092116c214895501ea165c10181fd037642044af48498852255407a8597109208fc89584e11ab60d042418de1043e157c0ff807d04ae2d0a424c95501ea121442447d192ce46242ba87d0852b447c14a49b7a00e006248bc59114e62d3a3e8c9170fa1254e22d883103fa06ea214c0f50852116c4aa8953043208842438c951ab6012c19d86fd21f212fc75b8764897f164c04c8f2d06aa12fa37ec1f10df9254e07a842908b6255410181fd037625cc41e859712a6) (q (ReplayFast.packedGroup 6 0x1c14858470796fe1c743838763021e2e0a383c71d0f522dea084c10919f6309c3318cf8821304243834711905e26f2383cc491ac6198c6b246fd919246b2296c3dd0a591bae452823d11e510ee293843a8dc7234c072891e8da33efc4dd80768d7f2a141f746b596d20db4368436f86b60d6404c836e8c5307940708b350c511ace64c82668d5f3b04188440b8ade102a352c23d11511a863db823d0f7d06ee0f881ba89d73d1c275449d893a0c2a328c1cb068244aa327c71b06da0de4723464988c2072424346478aca442c542463783ca006a316cb630dc118663d880488a7316bc43185391ce506de75581b68007117400146178af226fa30ac3a122fd153e2bc85771605132e3a48f01090112ee2b888be896b147459e43278b260c9a14cc2db052b0a542c98298893b3e2418442758a2609d224bc5af227d0e8e1d187b689271b8c21f8764885715bc285842a89130d0c1f7447784a637c2237cf1f08e510ae2d7851d0b0909e62c88278836f06dc56b441184a60b9c6f8440b8fd611dc95488c30382261a192c3ef064a0e6213ac5af04e90e8e0e087b8870305747a74275838215bc13a43279cd602fc193434d8a36230a198d2ad1ccd050e0a18144859b44e4461427985ce436a13ac5db0ed22ad2128c3c5078e17420edc0272229070e0e781da837f39e43c9416998be124c63c41559c76124c6e540d5a5424a0425b40c381860972010c46d004100f62d785b3126900862668021001606f49584021916e002c0de85110f2e40c4288800b037a09e2005c0190042002c43f8ad903b629b40c38ac505022b42010c019001614340108523007a15e40b48610807b006400589208043002c00c803d01aa055401081698b660f3c58b40218032002c46f81db05a214348a08611201e2abc2608a17162e092c1eb80211cfe2cb422884c71652149c25a41558032002c1e789c881ab00640ed800b007a0b44286856d16022224504818715ee16cc8a584bb059a08dc52690bb0d5e25e201ec1db0032002c2868a751502403c2d98a7c804315b42d790f105a61b74738863d0079002e010800b01aa0554569825082ab002c2918021037e3bec06a8169081605520dfc0d502d2076c010800b0a46268442989b1030e070c13a88c30b6206fa13ac40b12a1070e2b6864f0ca2258c33740d580322b940b4801901a905a6010800b0a1605a40e185b504a3148c30885791219070e5238a410b62403c51e41698a4649c40e1827502d216d412884cb21de11a419783ff01a60fbc2448acb0d0d09d65248ae10b6a403c56641c3932e26c42da81bfa01e26ba0b4c3310b6628fa0aac9690af21a9206ac40b12dd008606a800b02aa0b9c129851102d20084161814b037e403c6f68930837f06fc2d985b115f506fe28885230ada184436e854f0d262494215891c8043144429182e704a615b48dd86110586153c2bc8275004224920b4c5110016148c0b48efb01aa102c1e7897712fe15e451841698a22002c29181690b6606fc3084169879e27120aac00b01aa148c0aa800b0a461444938856d02d2102c8ca86110dba15e43508b1307462bfa0b4cefb24e20d340e141558a2249c41c085b3138d035606a85110016148c2b687190c22153c2bc892511c6210439c891c81ab05a4288815501aa002c29184cb08d20cbc06984110b6a094430890ef0af20ffc1f78565163a24144458af903ce1272208c523066216cc472433188d2034c265832f0c2243bc4ca857907fe0fbc2b48a9b149d05a60b4800a8573118c5a241698a22148c938864682ab002c29181550a2215b40b485b50c2216e42a885790c92242495081e710aa0ae20b4c7fd0a4618442bc899882ab14440aa85b524e20e0206ac00b0a4603540b48511163a18b20b4c5230a223bec0b485b503873bec938897d0c2105a6938896081ab0354288856d02d216d42dc8655106a226458a88bc837f15e445c4169879e26720aad271133d03560ed800b11ba16d4291851124e218442bc89d7163a29ea005c4cd0016233c2bd81db05a215b42cd86cd01aa22dc77d88a3081634cc47040d58016233c2bd81db11e2166c3668645107e0b4400c896f116e4274205879b11c1002e26680d50a22055431b81bf038649c4265833108de05a420886170b6616d4005892a8823076c16888db16be125c46b4169906e185c2d9884282ab076c06a82d11196076c2888efb0c2e227c2da840b11b903562888410801715ec2cd86cd0c66186406a800b0c2a05541de8168892f3bec0ed82d10aee45144ca86d30dae16cc35986550d6a21847738231046a125a35ac5b50b66255c2058a52899715b4265854d0a9634b2352cefb146225aa330c5af0bb5192e291881a88cf142c233462d9df625744ca86110af225ea234c7bd0a96155477744678a1a26ca0ddc46703750eb623483ac8bf3269c2fc45418afe1502277c56f13c90e6e2b7862c85230b84438421b885a21ba0edc01903b6086c2cb85230bca25145ab8b868437076c00c839b09de2d3c39282910cc218442a685770c96149c10d884e8c97231449c42918eca2d3c2c882e1255e19d4129914d05fa43945398291091d086e5a785170dc61d94170856d0d7e1e2411b81e7061a086c0b98b2489df0e6c0ed80190e4a13bc32586618b6616d447244ef8e4a0b7426884ef11b2) (ReplayFast.packedGroup 6 0x36fc0868cb70c5602fc07f8dbb006e35041f58db90e820c54070804718b6057c033c3bd0bbd00de02e8181101618aa016c05d0302044c6df805f021a32dc31580ff006e316c033828b04a609541f58db9103e00b46e0815f0e0236f46db869904da08d46e2406780ba06040868cb71f7218aa031c2451b6100de02e8181021a32dc31580ff008e3af2018c095012e00c42b180631ab200dc62d80a71772019c07f810d099e32dc023862880cf00dc62d80a7177202ac6d88eb71b82018c6ac844b036a019c2f6862709c500de75b8dc100c6356422581b501120f4c33d867f0be6189c0f0818f031a021c07f8037005a362c5dc8fa51b6208e404541e183c232dc0318d59012e1f62044c3bd011236e20f0ceb71b82018c6ac844b036a00d40b181d11b7202248f58086811302641dc8c291b79018e0188089035a025c04c8b2518b602b45dc80b11b6206d403185e9044e08a411185f31b6e37146d684e7057607e427a8201095a36f2044c09701322c9462d80ad177200b40588db1036a362c031820d0bd208a411185f31b8a36b4256808903c236f20e8c3bd23d63faa0c8c3f70d6d02a608187b280bf35643eb8bb880633adc04c8dc10062112c2238d591b7e02c46d8805f1b7602a41c4872906b6206424d40a98a8e370a02fcdc1079e017c6de80970132112c6ac8b2518b602c46d880a9040208341028d8b1b5a1cd43fe40a9812e02642258d59164a316c0568bb9036a3df402a85f480bf112c6ac80b11b62025c04c8b2518b602b45dc81b506320ee402f84ad0bea17c4333865724be10bc1d2405f877206d4100820d040a362c6d68ecb09ca0e9c33980558bd6018a018cdc100aa36ec0188c5b00be356405680a906ee36f2054c0ad177200b40da8d9501320ef40c8405f815206d40e88bb9015e36c411382231b6e36b411d867d0cf6199c33885f300be36f418c83b924be414c1fc8d410e9633b202fc4f503c242a46c581ab1d9609b410082bd00be022a0f0c3bd03c20c746dc423b836a0f4c2a383b91b860ea46de41d1836a02640e8867d07a60ee41de81911b79074602e8181036a025c11d40a9836a371429f8db1016202bc6ac8bb903a236f418c83b907a619f433d80a90ce20b6a0e8c1d11b8908ee2f587d083a306d404c851f0e7606466148db8815306d404b86670bd62e749458ced01fe1eda018c0551b7602ac6d8849f0ffa36f40538bb91b8206d405480311b7102a601983b71b2900c60558db1080e012c6de80a91ab202ac6d880a71772064401882151d96074423f920880632ee40188d8a83230c640da8099012e179c2f68f11044e189c7bc83491b6e122c1fc823b0c7214c467681910b8a13cc07f8a6a893f02ac6d885470a7e370c6e2840707530784866849f0f4101566e080550f7d017e0af8d4080ab06d404b83a90cfa19ec2f586710be601546d880ab016202bc62d8d5917720ee485587bd251501560da8227044636dc6d6805f18b620a46dc806300aa2ee2414d0c5084a26a46a0405f836a029c0548bb91ab2019c02f80ff0c563fdc65b43a9836a0f4c1dc83b718b636e40558db104520ea240fd2211a810ea62a38dc50752370a405c0ff24410dde5dc802d036a0ee46ca41b581320d7c0da8dbf06ea0da46dc8fe11b7506d604c81b51016370c1bb881e901706d41af8729036a02646e2880b103f36446dc481b82c6373c83f480b86f22ee4057836b8a7e36c20dac35f06f636ec057836106d636c46dc8dc3036a1ff61148dc48b9335047708cec883f049c6764407844636b20dac045014e316c0568d59015e36c42038dbd063a48b407f8133024e32dc6768163016e107c2fa85f70c0a089c3138fa1216236dc0c58269036a370220fc343010a11fc6c544078632101c0538c5b077202b46ac80af1b62107c6c590a90be217dc32b82270c4e0e9c6db84e50b92370422584e38476064220fcec308fe107c27147d982be03046a047d781fe18ac0868f69196d1f4694580ff0c561ede08687b68f7f3a1c6de47bd81fe18ac3dbc29d196d1ece1f58cb6899f35645dc862b021a3f2465b41dd899e07723d8c56f205516060de883c83eb07d40014505a05a1bcc2f085050a1629622a1c58105ae150a3d6c5af22cd1b9615386e48e8f38bc50d8d088e231c443a347a990160f3c4144701862e0eec82991e9010d19062b2856701a10dbe1af836f1e020d6401280f915410b6e29283a68573057c63942958b361b3c2b686110e02190212bc2db229a4abc3d3825318c20a5c0ab8e6d001e009415c82570abe0a547bf87a8852b0b6c8a692af0f4e055c1298c611cda003c01282b904ae157c14a82a1052e0c3475987a9875e19da3d3cf7322251e7e92a8fed1d0e4a7a1d5c5b922ba1842149c45d05260eaa3cdd2510bb1186e06b81850c351e5e28686e088ef0b2c23b47938bca4ad21b6c36d00011a9635288f687b302b41ec478f83960724014478985521634157400180020182083c1071e111d162fa865d0cce0c541da833509161d120c4c1990312053a3c0d0cb04411da61c9922c8ecf03ec07c80971d0108ce6db82331c1d1d8e2f285750c211d5616e84d088df11bc2be474fa032159c015474996de0d5239ec57121491cee1de8e8907691ce604b82ea8e531284834471d837a006238dc3b71f011c163008f1107f2))) (q (q (ReplayFast.packedGroup 6 0x32dc04080b91a8201ec05b8ced016a00d4016803120420ee46de831d166e1d640d58dc11b5a045c6ac805d045e3712044c06700c601440028cb7010202dc67680b91a8205d401a80311f7a370c0398f3106be0e446ac8dbf089a14ec2a38dc51b6210e46de80890489018e0188d8b0176080410680628177001465b803500ce02ec0228081016e33b4016803100e63cc41c88d591b7e113425440bb836a03b4043cbb9000a32dc04080b719da02e46a08067005a3d541af837b06360d641aa90390b26056c7bd4081800a32dc01a802d010236fc04380bb01b62ee42fd928a836308147ad8dac81db080401882450369036e03380310e9a019c0408dbf010e02ec0028cb7006a00b46dd80db0bfe1a449488dc107e6111c20a40bb86d203b46dd4087800a32dc01a802d1b7a0ee465d4081800a32dc01a802d010e2ee40408dbd14d2415a040c0871772019c0028cb7006a020401681d11b7617ec1b6408780ce001465b802d034635146ac812719da088c6de8087006a1872043c07f089637041e081b11a820f3c0028cb7006a00b4018808701761ba46db42238772313a0fcc067034635640028cb7005a438c6e081d1089636f40f0c3b92001019e0028cb7006a00b46dc90251fd62ee42fa85fd03c20dd46df806701b507866dc802d000a001c65b4067800a32dc05b80b90b91001e7f585f50bfa412c003806683a30e0c75441b59772362c01691f31b61045e0028cb702c6112c08b41b39d0e36ea0d0c0b707f23844858405587f2059402a418f816e42c20b2c3f307f2107c6df4147800a32dc016817302f235646a0815d031904761c5813900ed04667848f6f0e35045e0168ff52515044e1e28179087d041e5dc802d1d7502ae18c928d074e147c2728dc5218e29ca002c0d3005a00146df80ab020e36ec0898ced022e04645dc811d063606843fb8147135621dc0c0818f082a1a3434786010bda4a749458bd521fa05920c7c3f5031d06860838dbb023a0c6c0028dbf0156111c0c7cff11b81047608c8bb9000a36fc05581071b7636e4097802d1e1217bc340871b0239046605580310955045e018837506fe36e45dc804f00e5044e0028dbf02260dd41f68db8822700146df80ab020e36ec75a8dc1088e3aa46de8dc11552447c9364107800a36fc1b480ab01a623fc1f983f707e23704676811702fa400c6ac844d135621dc21e8aa904f2193451b40ab800a36fc08380ab1b72063c6dd839902260fdc0d9811919d9063e016838d17723c242f78681025e1c6c3df4113800a02ac6dc810706be36fc01681131b760e345dc8f090bda1a3c0978414822702ac6dc835f000a36fc016834504120e64334868f082a11342238d591b8204ac0b98e4e8157041c1af80051b7e00c419c8393070a2ee46dd8113005a4a2c2f7868101560fcc1fb8dc119da045c6ac8b6b07721d646de40ab805a4a2c2f6868f015610546de84470eb23702085c20900720ef41984107820e00146df810b1b760e7409581191ab233b422683f7123d042e00285ad020e037406f8dc3002a042c19e87f48217041c0028dbf07da0e7c0958d59089a3eac7438b7d15be008456c41079b8600540028dbf005a00c40c7833d020e0e1c08581b506a6074422684471ab237040b981a11f4e163c39341d19042133441341b59b8636fc016872115fa00dc0518dc1053a0fd4676410b9d32042a083c0051b7e00b46dd810703670fcc1fb8dc11ed233b20c7cdbf005a36e41cb8e871b7a0edc400812f889a111c6ac8ec91b8104767548dbc820f1ffc1e7880e800b0fac6dc802d000a0d7c0838dbb062a04740978bb900663964784412f883a00c436f411d87d636e4018811c820f106c20e835f07d636e4016803107160e245dc8dc300663c242f4865b020e04761de8113a02e316a083c02d1012133419b400587d636e40168031020e36ec0028ea9177236f4088c3790066043e78483b7062e3962083c3eb1b7200c41b08315021e04740978133202e33b46ac8bb918b600cc08383bd1cb1043e01687f0821700b421e880d1b8102ae1b880a99f264a2a01bc813098a205a016c0ff006e00b47df8bb8805b00b46ac80ff0062066c01b802d1ab203fc0b8816f19da0674081830904be32da04ac3c30117147c6e2405d8786054a01bc03101fe00dc6dc84a71772017404580a919d9022e0168d5901fe00c40b7819a80bb00c407f84a700ba2ee2044c201151901766df810b022232dc05f8dd080ab4884676403781fe00c401b835f06f201dc5dc4037806e01540168d59177203fc7c4816f19da042c08183e9196d015601b8bb91b62316c02a83bd0bea19cc7be90a90a7e08041028d8b1b8a36b40d5873503f636f42728b7080ab01545dc403798b600dc02180411b1632dc02e8dc308e20ef401c8f5f005a356407f85f51fd605840d98d4080df016c676405d81fe00c403b8395071a36fc3318dba806f03fc02e402d81fe00c40168bb9006e33b408086df196d01760188f14806f03fc910802d177203fc0188037196e043c02e8dbe80bf00c402ece811a8a36e46a08cb702ba3d9c6e0805d06be112c0e88fbf18b501760188076806f00b45dc803100dd00b60c080ff00ba04343158cb7017e017c6e0802d006e03e407b9221064e028c6a08fdb24f236e46de84250ea100de02e81810226) (ReplayFast.packedGroup 6 0x36ec01a8d59000236f40028cb7005a3a745dc837b005e0172032cdbb00ca36fc03180351ab23a745dc8371000a32dc01783f31b8200046de802d00f236e403085e90be601ec81c8d41145a019a03dcdbb00ca36fc03180351ab23a745dc8371005a001465b802f00c217a42f983f31b8201e46dc803102de066c0788067006a3564031816f000236f40028cb7145a055c6a040678eae316a032c0351ab2018c0b780310246066a031cdbb006a35640188ced00ce018c1fc83f71b8211046df406380ce018c67680011b7a36ec032925f00f6180c3388b9700fe37042128d41006a35640b6835f02ae003c82083691b7d01fe6dd80011b7a0c64676806300ca0d4403d86030ce20e9c272848b006a3564018817300fe1cdc6d68089045a36da044c3c918c901fe6dd80011b7a0c64676806300ca0d4403d86030ce20e9c2928dc480f733b40028cb7005a4862032c005196e00b4032406799da36ec0008dbd000a32dc016806706f6019492f40679772018c6768dbb07f237041bd80351ab205cc0028cb7005e00046de8dbb063200b403085e71e22195c9468067074d01e601a8d5902e600046de802d1e12179c36d86570e26019e28c91d91b89019633486072431018e0008dbd006a35641dc83b718b61d5c6dc403580ce316c03d806300ce316c01a844b000236f4016811914a1018e01a844b000236f40028cb706be018c6dc803b062e0edc7b1406380ce017e0318c5a807f0eec8004035806a370401f80791b8a017c6db80351b7e37040028cb7006201fc5dc802f00ca17b434c86270e6e11340a3407f8062019c7e58c5a80f7018c6dc407980be01be11a8db680bf00d46df8dc1000236f4016803100ce113462d80791632371402f8bb9023236e429f804b1b6202341178dac80bf019c62d80351b7e37040008dbd000a32dc02f8dbb00de36e41db80db00f501be0188dc100ce316c03c8b191b8a14ec6e1839300dd01ee1db920280df019c037405f806201e40bf83c5014900fe6df835f06ea0da46dc8ff31b7500d66e0803f006a017c033837b00df1e6462d405f805a001465b8dc100be2ee401780610bce183c300803f1b76019c62d807b19da02dc073806f02f205fc6a08db705aa3ed203dcdc100ce316c01f8dbb005a001465b805f177200bc03085e702fa01be03c80011b7a0c64788834b006202941e4808a80bf017c01a80310b4d017e0008dbd007e36ec18c80351b72017c1a583b70916001465b803b000236f428f8dc5079214c429a84e502ce11b469c405f806a00046de803f1b760c643328005196e00ec0008dbd00b7196c1db833508da059c21e4035806a0d7c0008dbd007e36ec18c8005196e00b40188391071e2ee46e1802f00c2005408385e70c263c44300834b15122c646db8227045a36b439b817902fa350467680b902ba3ed479382fb01cd00d66dc835f000236f401f8dbb063200b41db8035072a2ee478486db0bce122c7888657074e146421e8dc50b8602aa01acdb906be36ec6e180351a8205e402ac015006214ec3618dc4806b00540008dbd076e001465b803b063200c405c815d006a316c2a3853b00aa36c46e28d8b16322d9c2388db70cb234e411685d509ca36b40d2821303f5015601885471e7e36c201fc181000236f40028cb7005a438c6dc803b062e0edc01f835f07160e245dc8dc31e12423c2f384710c1e195c6c583a70226151c2728d411b62194c05c8fb50bae07b46d6403f878a0d540098ffd21c600fc1e28355002600c400284231d6a10fc047813f02f2316c39781f8807f36e4002802d00623fa43f88073177204fc1bc817d02ce110a000c00118b6016c05d400180b635640028cb7005a00c401f80a307823704000844b031a05740478d41001e055a01fc03124b100060008db9007e00b431285eb1e122ee402a82e51b750156310806f005a00046dc86250bd63c245dc86671b82016c6ac803f000a082402a81650e0a017c676406f800236e41af83611d5236ea02dc07f0062016c6dd83bf064602940b88db7046a1a649278dc480b700b40008db900b62ee478485e71e220ed40378ced02de01fc0188095014901be01f806f005a00046dc805b17723c242f38601006242c40ec8dc080df001465b80b5016e01ba02dc05b18b600fc09c8fbe80b7001465b805b1a82058401a405b807e016c676828f1b82001465b80b7000236e4016803100f636ec1df834e80f70d8485883f90c1219b48024001807e001465b802d00c6316c0e88dbb006a058c0b08d591a82068c5dc837b0002179c02d8ced0e0a022202dc0c700b5018e0188d5a807f01ec62d8063007e03a2031c0ed1b820e8403140ed8782495c03d8c5b01d300c404740db8cba19f45b5407b80f602ee0338d5880f70e8403d806301130a3c6e0407b9d0e01ea043c0310e9901ee6df8dbb06d201ea040c1051d621d7a03dcdbb1b7e001465b802d1d3a33b41478dc1088e0fdc05b870501d2068433c868d07a6105c263828280cf001465b81630069018e6df8dbd000a32dc5dc802f005a0dfc03085e70bda3c443478063185236e43af81b280c7111c6de802d077e36ec1f9841480bb3e4c0304035805a019c031805101122ee401a8db1209e08040d840358112019c0438201006a0d7c1bd831b1efe0d5201ac0891772019c0318051000a)) (q (ReplayFast.packedGroup 6 0x11a202bc0bb00ae08b445e85d30bca086408e4057845a22f41ff82030436082412985d30bca00640de811d130619d40e581c9040a1afc41884290a9e12fc283859b05362b0c02b8ace845b174c206840311fe08e400c81bd045908e620182138ba6179400581bd0425086e2e985e50436103420188ff001606f4116821384720474109913922d108e64619139137d08b62f281eb0447184408e92471211086e2e985e5117a239c00581bd023a3ccc31d86d70b3615e40f542198e5645242888adc84272c342888ac8841f0f741ed878f003108261508298840b0cf41e586be84070bcc2d880210bca245400c81bd0a0604743ee41fb8b224644173918f228605e430f85cc83db133432541dd914608f447841b58212359c67e81011985058e8e088a6829b0f344fe4119829a04640b1414d829a10cc2d78171040607740f684650dde1bd40da86a715c61b9417841ed886616bc0f68405030a3dd457189ff09b21cfa0f6c1ed140220142108eec83db1364372873f0fc507760b88203029a0ac4219857f0b5e077431a85d9059e29b453781b509b21a8c13d8b9f0fdd07762d786ef0dee06d432a878b14d9058e0a6816303ba0f4453041dd83da0ac42dd86b103b9058e2fc814d82c605340fc8a9882c707e45738ab90ade058c56a41f98b5e150429c414d84060ac42d781fb029a49342de86970a361b3c0fc894b01962bba0fdc5bb03f62b542918538840716bc8e886ef0de21a54367924d03f22b5421591d10dde1a5492685f915a107b6102820303d908161e88872840705342de851d07a22a520eec1fb086610f452b820310be0b5c23286ef0c8a1a540da82b514ca07740f383a11ff61f34441866f0a362d8c7958b60840707ec52b814d056e49342de86930a2e147428d87b11402280c0ee858b0f3d07ee2198a5713f628fc23286ef0de206d436781dd23f207e42fc8ad483f315fc20185410b3107b61e88a8e83bb21fc5688ae913fe0adc52141d1a3862cba0dfc58b1ded06d62b78fc4836716943c485ac83630e0493a41a58a46166a0d1ced90d9e45442c0859a834300dc211419b8b6227c20c8c71d02390636090816c82ff0d0426f41138b5e176c31f81130f5905d61e6813e82e30f4409f416f87ae10d42be86ef0d5a1a54213847282db1f0c3e3410b86c2042a08dc59d03b902fe05f811a8157032405541698e161f1203ec56100f9059e1c989f682cb2aac1d941638b661c3a0aec5af0b09056e26184ee828f216425b411b82363ce209fc903079e23f2097c253086d04762b683aa8233061c3cd4117a1ae055a089c24b044a09ca087ca1916620b4c54140e38b361b34369862f0bc2083c071849480cb149c2c790d900c9041e11e88fa80b300b402c40f1946a0062076ca351745039e23986ab1ce20b6483a40db82d2320201bc0370836107441383cf101100de20e87c7083610741ff80e701da036c05d800b006e033c22e8f8d0b3e1b343198107055e043c07887b9256a1eea087c7b91e664ad413087df0492164483741078f723ccc22e8107256a09843ef82490b2228ec148410781e20b7415684d1093a3dcc18440f184ae0abc13c403781e200dc366863310561ee479992b10fda4ad413087e90aaa10443ea8862806f00dc40981bf102103c62cf90a3006d036e06d841d0f9d03b606d841d0f52039c06580f101da10741ff80210af2166436686950d0e0e84532881c81e3107426680cf0f9103b620e83cf0ffd03a62d990ee81cf10741ff80e713a22052073c41d079e080c80785b1100d036e20e83ff0aea0f3c06d85990d9639c407380e9233a201a073c0e7067a0ffc2ba80db0b321b2c73883cf083a350c26b80e923a22012074c41d0ffd039e01083cf083a200a06dc3cf083a133440180cf867a2092065c33d09ae350a063c4d505f102ee0de800a81734a047818218816f3ec4783830c816b007c0068c95039902ae13e80f8814b0fe440d4095a43e120a047cd4b057235c2046c5791129022e28a85da81132a2442d4087915e226c0e088d480ff21944a3407b87461f2203cd0bf0332061c0a7406f8a361412033c3cf140901962938aa50b1e116c5c98af31bae39f494b90650d8a2062031c0750da1017e0b88e4e80bb0a7407b80cb07dd016e1c28f0080ab36640c88ce880771564166403583c6163c5a64031807608ac6f5402f8436033c731402d8a3a146c4a440158f9a214c3a9886a800b026c0bc8641005100060188db9000236f400283b900bd0016016803b1772016c1af8005196e00bc02e80311b7201842f78681070a370c00a8dbf006a35641e984471b8205cc02a4031800a32dc016803b177200046de805b005e0d7c087401580b60d7c01d8bb900ba00d46ac80011b7a00b401883890706370c6dc8f09076e005418b908f0bce11c432b8d8b0e26151c29d84e51b62371432983c7168e1a646db405b800236f40318db9062e001465b803b177200bc01683791e1204641db908f0bce17a4236865700b6059c862889d1b81018e02e831b232e37141b58dc5006a3564811806e8077017404380631b7e01740008dbd000a32dc0168db900760c5c1ba83b70666196432f86570d1e1c4c2728065071a370c2f2812f083101966dc80011b7a018c6df8375076e01740978a9080c7017401a8d590062047202ec06500c6) (ReplayFast.packedGroup 6 0x184431d81ed22a227320f9c46b03e6060a0ebce4d06f2300a0c2c1d32111060e0e384fa80e336344dd807082df098445e415b84c20b2202fc30900be0c420a6c38d2169040623c856a81cb1c1c0b6409f813e3fc206bccd71a4a04046c0409f878a3ffc26c8ea4807b00f40a682a702da027c20288bd1dda00f40a682a702da027c204813f1df2056c2fc8191080a035c07241158b66157206bc24b108a24ac49c893701ae320c2d983d708a63f42072c03d029a0a9c0b6809f080a3bb4469409f813e00f415380d302de05b40a68eed01ca234c1e788ce81cb03941258183190624ac31883d70c7a1a0c1fe8d3b0ed610b416590f5127d039607288bb117a06148e6860d0229027e0b7809f02de00f4153816d029a07d407281d7191a035c45d8203027e47841028161185e1d5c5504205a30622f2101c14d007a0a9c0b6816f03ea039464680d711760f5c45b8eed03ae0c0c6868b4b0b0e17e477c88bf118214442298203065e078c67884c304d60e6a101c01b1d660ebc5c041f582de00f4153816d1dda22bc06b8c8d03ea32bc0c286e283eb00f477682a702da05bc45780d706060c1c66682271985075e64680d719ce061445e4083810622da0b7c03d106a3bb441b824b029a0a9c0b68843108a03942c391cd0d16178c69d823104ed05762178844813f00f41538eed01f23ec404f864282b7160c2c388d6829b00f445c8eed11a22104153816d01ae320c2b8863b123e0f4447f85f91242142c2dc85b31239027e07c80b7001e093a037c46309423a1c27c40678d723c041be40598442010c3ad403d80b200f41024059807a3a6446385ad00ce136c01e80590f7222e445f806f013e15f437985e10a3a16b426085a90ac2142c13f846f0a920d14197823707320c4409583ee813f00f421988bc80cf04fc01e83d11179016601e88b900b201bc01e8e99118e22dc0b788ba80b300f42d6805909b622fa02cc03d00de019c7498eed027e22e407f80e5068e10241b78d1d1e72334a01ec5ad1dda00f402c84db119a0f440a6405980b200f40ad806f1dda234428e832f0ae2234c219846f13fe14340ae403d80b216b410185ad007a136c04f813e82b73a6449f8119879e246a04fce9300b23c043c140599d323bb402c88db00b215c42d68eed0232136c466809f02b5046677680590ae2075c037851d0b5a13042d485730231075e28581d18a1a27fa0adc06f0a3a16b426085a90ae63bb41528118813f3bb42d4805900de0f4404f8a170a3a15c42d684c10ae6157c7498e99090e04642a281f50006419c1888a9d061104662d786890cde1af2073c30904220b0204fc35f013d01662d680590b5a136c01ec0671d320dcc285803d2379016674b806f0b52157c7498e9900b2039c7dd848681cf3a64749806f00b216a42af84870f5e0c4202cc13f06ce41a4545906b00b20dd470d406f8b5a16a42af8e931d323bb408c806f09b6039c0e8815b015a02bc18841d195622c0c1b38ffd06b20d6c8348a8b004a41ac05181d101fa298c1fa8d0882b73e5c24340e787a23bb474c85ad1d26019c073811900de136c0ad85a90abe158c4fa88ff04120b2c16b81d7147108262e086ef0c66099424341d785820c2418580b10ec2121a0adcb3107a22aea037c0e700ce3a4c2d68e991dda01bc10081cf03ae288c59d807f0496144c0ad41d7898209d44a0406f81ce15c47498e991dda24e44a688d7128201bc2858543125d01be2d685a90ae63a4c49c8e99129a22ac49184331dda235c260855f0ac623ac104894908aa01bc81b81d68413276429a8e8e838f4aec27f415b96a63b8a08cce9300ce3a6408c406f929a25240378940823310f40e383ed1991039e74988c080cf039c7498067117a0f3c4da406781ce3a4c033811901ae208a08cc893079e2202033c57101ce3a4c74c8119112e220428680668233039c7498e9902322cc41e78aec823315c42d4856101a60fbc0ad80e70abe3a4c74c806710f621742868aad13b22b6c08c8a4480cf039c7498e9901a616a42b081c707de019c2d685731dda1b6416582d70612115c5d381450046003c0128991148a0f3c473415b81ce3a4c58183cf158d039e74980e701a616a42b085ad02b60fbc78088ff0f06080e22b83d90621039e2d684db02b6019c2d480d30ac23a641f7832f1252039c58083cf1589056e2d480d30ae615842d683ef065e056c28e8203117a244449585710a1a2baa101c43307a211bc09f84db057d056e2d4856101a60fbc1978e99087a16b449f8935085e389c200813f02b6136c4a3409f9d26027c2d640679d263bb40338a01079e2862033c5a90ac2034c77683ef040a15c403385730b5a080c5038a0f13fa10d428e879684070cbc74c83cf13f2080c1e8846f119a136c4ff42059dda22f41e7898c80cf3a6477680671439080e219842f142906462b784ba80af00840c8840300ae2cac2d88579040625c202bc019037a015c0c8840311a61e4c45e41918406015c2f282130ba606443ed42038406100c0f5420380ae179445e88d3256a06f400c821880af179402b80d30406230c10480bb0409082606985e503d611a2101c5e5040602ec89c4203840616c402b80d30bca140c30884690c2d080e2d882030bca00640de85030445081620185790d6622f2101c05701a617942148ddd0a06)))) (q (q (ReplayFast.packedGroup 6 0x16cc2cb856d0ff625140f68467256a0742074c0570bca2b940748068820b070c16e84d1022e163c27b8b65020a05e416286530015045e16e84d112ca158c76388850016194c0828116817702ec95a420d88ce2de40e842098efe13842c7843a811b21ac43e808d10a5080e3d28b7912b107668a88f3313a50556388892302aa27a20e0cd5b044106ee2c882e90ede173a0dcc8b9085e22ea0c9c5e500ae43ba0aac48d02a9062e2f280571b06336401781f5032631fa04ac3db1f6d01f60e0845b0b26094c2b5807d0cea06ec323407d837200640de85230406491c2c981c108b6006403e82530ad60f6c845818b07aa11b4245818303563d6c7ae8831012a010c59083df02d60762101c973023901f603e8ecb231d06ee0e481ba83b323fc2ad843d1c9231f41448fae8317062c02b92b90382116c2c982530ad6491c107831e8317062c0dc41c1837200640e081950d9a18cc0de8f330a46256c08e41c183720654366863308b600640de8f330382164c0e48647233615aa0e0c523257216fc3ba877300ae21b20dcd2471169069e03a922d090d01f6293845b04a60b9c03e903e834b10d43754195834a15dc2bc8923032a069c0d2857912410656291859f00ae06542938fed17260b1c1ff81a50af215cc00c80cb035623fc21d8ea91062014c0b541a78016148c0d2854d0a1606f423a86a90a9627820cac5231e6a1a740d2418b831600620c7c1cb0031062e0de850f02e7148c08ec11d0a96155479141618dda239a083c1071159054e5c58a2e827322f477288e6826710c421a8a06824f144c0e08c8b22a1048e0bb817921e9047e3cc8058820b451c7c540c18d9a18cc01840afa2a21f92052c50d201d02162b1858f05ba14c42e88dd50ed902066148d4280d3243c1e7892a807f03d41d740398f3231cc01f8097013202bc0568df70102041407f8069014a04cc0428d711c52113463980390182023a01cc4a900723f8470c40a5807e041403480ff015a35c4057879918e6417c66580a5051a2d6c2fa85fd023e42b4683411f98e6332c5ad85f70c4e049c2d58e28820b42d4040ce21010248b44c5813e8103020471480d986d204fa040c03f00d203fc0568d71015e37dc3cc8c73024e04cc6838ccb010238b405280d916ba0bd417b82691c1a3f041148e30814b37dc63980858402083437f8f5b1b4d020622580a4807f1e64639807700e63e5c2d380ff0082369c70c8ccb02a638b401f8e21031e17d431280811c5204e46b8828d010a2d6c0c58df704020bd41204081862a03fc1b180810a42341c08f8d70807f054c71680730082003c2d380770f32048c6658e2901fe31cc01f811f1a0e04143018f051fce43ac6a5403f9c32332c7148c731ae2112401f8e871c49048e0a98e2d00e6010466585a71c32004c00880770f3231cc09c828d06aa3aa40918e251d5a352a0a9c79900e6003c0208153199631cc146816102e6055c6a5415380e6004c0ca815306aa38820cac3c502a638820c7c0ff0cce18143af8e29024e063c68341538b4e38640398041199601dc07f879918e60d8400341239c3231cc1df83c71c4a38c453f83171fd617c432b83a709ca31440ff82bd046a3832076c20313d5039e3a38e1b18ea26e471140d981fe1e640998c7320be357c665401f85c608fc00f8b3f16e613ec27e855f0ef902c626e84e108fe0e6201ac5910ac200d2044c895109a1dda018c8bd240205ba000c58f0b220c2411b8589011203640108001117a24dc469893913aa131c076893a8003039c2c8858f0b12078c04480d9004210b42e8830b061202c40c08209000206545b980570bca00c426e8153024638a2018c42d0ba2163c2c88209032a2d041e1825101fe162410c81c90422085c0548e29024600c2054c56109c211fc10d40319a0e38840188e2518e60fe45f189f3015100062c8858f0b12000406c802103023ec40a985911f6216242c7855f034e138400c821120c211fc0dc803707d208c412641b9885a17442c7855f0c6e060c7598530834f120c240906107da0f9c0d3816c82a7251426e923914220a0450440e790f20c2206cc933127a10bc49340898b220c2c184858f03c621d42c780d90042054c0448213161502262c789230ae6158c04484c10b36006436681bd01ce18cc45c8f3311c5054e06c818102a6266c495415381b200840c0858f0502054c1098b2882a7060406c8281117a163c2b9856302a6022449c4153898200640de80e70422239c79988950c62015c34986151ff503662c4858f1296084c04484e1040202c42c88209037208640e482111e3a11fc06c834f02a63a841378e0b1bd2352415989de81b30d7c2c78591041216242b08eb304a203640ec821b865a295206cce1718e2387c06c8039077a1d12044c0010b1e157c240822304a202242e1821a84473a847ed821b9c5a124470f42138b12163c4a284dd042638b41288ea0843316242c7855f090e2c1424141b9816216242c8858f0abe158c16180e7228e40e406091e3069e0944109848709060f6427081b90289084e2c4858f128a137471685c3011108268d8820a840b0a4c0de919b086d040e6f68a6502960e843a7401d997a33d40818bd2801b003400e401f801a007a101cf65044107d672f83b918fd07ce13387a4830b009c0f9401f803e4ae40c241ed8b72) (q (ReplayFast.packedGroup 6 0x16bc00581bd004215b47d686cd041a19ba059c11b169102c619d8341166902be264813e815b103c09f40a9a48e04fa04ac09501e1026e26980f0812b134c047c0cf027d017e010805f0016268c53681bd0ada454476c869f14f9017e02f809506ca023a04ac08f098209a416880d50c45023e05d8021117d017e010808f00be3f7c49b405f804219542d7856d00be244a047c021108d022628c84b4810b228459c407d84c6475c58340658ae2044a02fc50d0b7100fe3f087cb1166038c44c40378cde16dc2d88173118500d636686330d9e15b40ec869f015d00965bc82a50eed007e00082d0803b2a8c09f40058b66474a000c005010a03a403280190392072c0008073002a007475b81ff154a21a2000c0e900ca00640e480050002021403e9247067a082c323801f03fe2e3c20e8a5508be009200fc33d08ba350c1ca8024803b001407480650032014c0e4801d010a01f42cb8fbb0f5e01d400a831103fe04f410489da803b0004042807d01d201941ff805708ba4ae400e81bd03922c8c00f8025841e0cf42b580c307dd007e53c8ddd10d24ad200ec0e916462e8a00ac7991f760872002c0e9000a0074032823f004a1d8400f85e51e3a072c0de830506020004042807d02b2015c2cf86cd0c6600c41e78015011e1cbc23d929b07d22142012c01901d10076074801901d200d422e807d00ca007464a8001010a009401f8ffb042a02ca01ac06501d207240de8c95000a0b8c00085e5006a191c506805708b6167c2b586cd049218cc0ad403580ca03a404281c903fe026402440258a560eb42e58a92803b03a4032807d0172007426085e5096e033c434401d810a019407481c9003a07fc30c401d804a02140c081bd00fa0074042807d16461c5c2cc86cd0c6600c40dc83cf1e6627b2012c005060603a403281c9192a0004042807d07fe015c22e86470ad6126412e80c507de051419e87f2800b00040028b77061900760e180c10b3d001600e83e701d20064074806507fe20942cf86d30bc21b34319859700fa00045bb830b055a04d42e78105087e08fc11b85cd0a2e02140de81cb0ec200c41e883cf0a92140c00292c101ea071404a40058c92173c0be8597000a120401a8b930d362a5a00ec0010b9e041403e859716ee10fc185817d055a05041f6800116ee165c03e80e900ca0c2c15685cf020a10fc0be814101a6026c11b85cd0a2e02144128649003a015c298859f1a6a1a6c36681bd0e9218cc0f9816b13de1c3200ec065047e0004042807d01d211745918ba3031e03143b0802901ea3fea000c0e900ca165c2b0855f0b1e006400e823f0ec2009424084e1006e0ffc02b84fb003e0384000839907fe02b201bc07d004a158401b805f017e0fba02fc07d01d20194042858f003a08fc2af80190ec2165c012848109c2017c01b808900d202a418080b1028202dc2e8839901c349e41288ffb0a6102de412859f0d9a034c31985b30abe00640de85c309f607cc87740b18ac202b67ce83ee815301f40748065010a007411f855f00321d8478e80250902017c01b8089031e080400088510b8e1b0450940898b2e0ab46f380010b8a08bc715403780fa021400e805f01d2165c2c7855f004a12042708395006e0ab448581a107d232a202fd063022d00de07485970b1e157c0128481006b1074270402581d20cf40748065003211fc00e823f0ec20f9c0128ab300ad009607480650b1e006400e8869047e1d8401a8df50456376a00ec06501d2007410e80190546157c00e85c509f6179402b82c901d2157c00e85c509f6179402b8085003206f42b98088803b165c074806500fa02142af858f00323c4c054820908fe065c27c92790392082c0c78561004a00a41d6801d083a0fbc01b8131073100de054858f01d202142af80191e26065c27c927900fa082c2cb800106222cfc05680b0803b03a403280850abe163c00c8f13032e13e40e4818f004a01f410580290b2e02a4104847f24f2085410082ad016e038431b800100be00dc2e3801d0a7e039a012c0e900ca157c2c78019015211fc2cb807d010a3c4c104819709f207241058561004a29541d782ad01321aba054c0e900ca02142af858f00323c4c0cb84f903ce06f40c7848106560ebc0b2809905960f9c079807300ce23fc09c84030945021603e80e900ca08042cb82dd23621d542f2805702d2158c2c78085000222147638251055a07c45c480ff0032084410a8f8b026e04ec0548c7f03ea1d74600416981d20b748d28b7716ca3adc1868179058a1d8400c407d83f603a40b4807d090905a603280e925720bf4728845d00323e340de81950daa1a9c36686330eca10b417085910a46165c2498b771d6e06ec1868fcf049208445598ffb09023a1c05883ff034205bc77a83cf0119019603280e90032419477f89070e3225cc0c9406581d200640e882dd0b9a469430591b1052e165c0b48ec71db63b3c2b4825b00ca07546a182ad1dfe295427041d183da03a40e8858f17463bfc8328906832f17142c880e90b2e00041868197055907b607481d10b1e158c16e8ec7174636bc3d3815683a3164402b857301d22eb48b9871d0405070e768844e822f0c1c00041058b9e0f242e640e981d20654366810500d216cc00581bd0c6615b433784671e661e8a074c00b037a03a458e802100d2) (ReplayFast.packedGroup 6 0x36040868bfe80530fe4085401987b600a2000c019079e0002059c43f020a10f2054c19d0319029e79682470441029649184350f55008e01182591d9e06ac89d40a18b461cc4422407f829e066403f808700f212e204dc40b0fd616bc2a9809b139d0276342800b1c7a0364720409b8dce049c4c440738a0201cc5b440958a1a23c2047c161224a22d2046c7b907461f542ac4089864218da042c2c305fe00aa002c5b30ae216e48938004805300a40fb81c704e100260c880088103130c46a407586be0cca030c35f00c101ce1bf813e80cf102409f405f880204fa02bc1810e65001e1ba8006807f04943b34037928e24dc8ab8920805b06640a7914b217d00ae42388bf0f9224dc30d88e8804b22f447381990ea50086033813e803f029c02c4001800224f200cc0011231002e044808480071e647dd80ec800315b400580250002000c00f819512e6006436681bd006d000e01280010bca00842b69195129e22b428489c10c221b342bd819511b50006012856d0002000c0ca86cf162201ca000c021000204640464001801600640de80250ada033c0658b110002065436780728003002c01280010e2e02ec04a803e804b002c04e808d0ada00ac14981bd00d216cc012812f11a2028480e88b88057213c2f2856d00ae167c0cd86cc8043002c010809d011a01a4218802b00ea00b41e880a8805701a4218845d10ae27640158517221213040404021811a008428781f911490086005808d0aea16bc9388715011d002e010805f11aa02944a3800b037a15b445f91510e4a3b64330405f80be0084489809d032a095c3668943135a22fa02fc021014a251c2ba8847011a244c04e88f700be061c46a852324e23ca44b785070135029600581bd0042000445f805f0e4a05cc46a409d804207bc0468171014a027404680cf0032167c0de86cd0daa12f431986950d4e01a479988390362238a052c09d011a1034201813f0032033c0de811d01431434486409d916e22c42da808d014a22e2046c8bd001606f404681950d9a18cc367856d04c2155480d8910813711dc4a1408d804222f449b809511a5022e7ce8fbf044101d62f2910880e7270c034406f829e232c47b88b318aa23e2021c1310f1900e60a087070d4100d60b58399027d00c6176815505de1c7c391842f1ba5009e39e91bd010d00962ee8edd020500366ab8d29084a354a004c1cf04862e140a9807f033206243758405092d000e060800300ea00240608003008600947dd81bd027e134c3cc81cd139600341ff859f006a22d2006c0c10006010c03980250f323eec00481cd139602dc09f84d325721ebc013800d0e72165c01c84e108fe080402986bf028e01bc3bd8f99142628ac20686c70e060a6a013c5970556000414f4025801203fc06080031f76010c05b82d1003e0bd43cc81cd0f5e01cc64a80991f320034098813d0d7e0ec423f818a801b1ebc7dd83108013030400180531f76010c0de80b7027e008c0d581ad0392134c3d78073012e002400f82d1232a055c8618973061e047409290ed0c21002606081ab016e118401381828007000c05b813f09a60024209840d0f7203c43f34009827e02dc060800d09a600240de859f0d9a18cc45a8b790eee3ccc1028b90801b000c00680b7027e104c20687b901361f9a006c0c1037a009445a4009818200242cb8003055a007c05b813f0062022c23f842320d500262cb8003055a030405b813f0ca20724018847f09c20024006808d0ad2108c1f7408d894a14b424d400d8392003475f8647093500c62f2801f027e2f8c1bf80308007000c02b80c300060004018c0c1037a22d42f2859f0d9a18cc5bc80bf0dce15143084003816e0304073809d0186000406a859708fe11f40de813f09a60284514917113e61ae436683ff07d60f8409d86330b2a15ac755803104ba1bec1e780cd0006085435a808c814304fc05b80c1013a11fc19d80b301c202841f386b881c311fc19d847d2331035695c833b08fa2ccc21b8f5b0305030e05b80c1013a11fc19d8597027e0b4406180e101c6028406a40e3816e0b442cb80c108fe11f409f8a2901a903862cb847f06761f0414380d5855627ca061c0b705a2030404e847f067611f409f86b9145202842948fe0816b1c7c09c40a186aa12bc1df8fec813b035405b8825018206f409f8001013a117c1fd859b0d9a1b3c3198481016a165c27080b7104a0fec2cd86cd0c660f6c06081bd0936092413088b4813b000405b882501ce03040de813f07f6166c36686cf0c66030c0e480a1016a0d641aa845b013a120432386bf050e126a05ac43d00d215b4327832901c6454434f8a04814303743c380a1016a0d5427481fc818702dc41283fb0b361b3431980c1037a04fc034843d0b660a5407180e10186075a073c0c1037a02dc09f83410396209403485b301aa00041fd843d052a166c366863301c2038c6a180c38186193a071c0690652454409940e180d216cc4b9876281ab02dc2cb813f05a20aac6a1800901872c8454540c1803202da05fc5510aea15ec1308992811702dc2b6813f0826103416f87b90fce1f4c40085af0aea068c04540bb9196038c44d40b9834a041a05bc021016e04fc1e88a16816f017c45a8021027e002c0de80b7081a285c07592b4816f002c0de8001004202dc5bc8a20816f))) (q (q (ReplayFast.packedGroup 6 0xe403d8baf1a9a01542d1400f800200f40ce80408007000401e8003033a003c06380210b4200ac1f183ed245a11e42b5804181560392015c63706b200d40218a5d034d00860008003001e00f40ce85a90ac2157c2c681a700420fbc79c818c80430004001800f0b52157c0d3858d0ac63a6421e80c7007a067402d818d219e3c1c0bd87850146010438f85350465000e00080210a6e00f4022800507b60f8c1f2802b000501160158e96800701147d580030f010116000803d006a0d54051819f005f1e740a0402b8002008401e83cb0a6e00ac009800507da11fc0a1816709d6433c0778ba6805715941ee83db07c61e3c24340218002130401e802102e223d2010c1710002008429b88bd0ae201a42d9896d0056098c4488175243900ae4ab80651309008600080690b6600840b888bd0ae201f44534021800200f447a83cf11e1005603485b30ade1b74349840b05fe2a1c27c8557014a13b2007c0011d2a000400a800f007a0674034863700560fbc0108e8706aa027c04c80a3029a0244736805d0e0e005a015c00107ca003c069803d002a25bc15484df008600d424d8253011d008600080150c6e003c01e819d00d20fbc01a82431f5601dc04b80991cda017421f83af002e06d437580670a02057406b40178002073c01e819d00f6054400b40158002005401580ab0ace003c01e83ed07c6067426080690b6648b4154870722ca0082015c00107da0f8c00a85a106421224022800f007a067426080e50002011401e928507da067403485b324423c8407b8f6705863c2c0568021811a00aa00bc00d0f690056000800f098216a42c5805b00023d2c2d48563007a16342c5855f1d324a14197896f002a01144f18b37012e18e48f884f902ae005c04d809c802b000401e85a90b1a03e4054400f801e000401e819d00260f6c1f2801506aa028c031801f80ba039200ac0630069003e1f18f4b001e074c000801507c6003c044803d033a01c40c6401587c60016000800f002601a401e80150a6e001401084eb003d0086000803d21ae074c7558f4b035206ac01185890b16168421e8021043a3d247bd927701fa3f6c01840219ab63eac3fc401f8002003c00983ed002a14dc002802100d20cbc0178d5b1f56025c04c801f028100be000800f0026005429b83ed000a0084034832f007a1e0411081411e923dec00fc0fd250a06fc39084c10b42007c2b54021800200f42b181b70b4a074c0b384eb0282032407e80971e923e8a002c001002a14dc0078013007a0f2c1f6833b000a158c59981b70b4a097423f80c902ce13ac0a040058002005429b8013018e078c2fc8f01067603fc01e83cb07da01a401085a5213e407c05b855f087a06f47cb878f1f563e5409280990c7247c40688c290cee05540a58005009a043c05780db194607844f340058002427c21e802f015e029442e80051349008600085a1020100560008013007a0f2c00a85f9245a02dc154878908f202c42b54015800200f41548001001e004c0b68015015601a4197858d0b4a15ac260801f88a20dcc2d9872505fd0056000803d033a0fb43838f151d8a007a009c00100d216cc1f7800f040200f401081bd00263a642d485ad087a162c2c684c1002a17e402381d303b606140d58ae500960d7404c8f7b0091012e000803d01a600d47d58779025620b401d873d0df1011e00085f90d91005600085a90b1a162c2b18e99087a06f401e804b1f2e1e340958015012e02648f880dd03ce055c1ad82c3016a01060008e99007a35cc17784b300be3872009c001004206f41f780d300d2003c01e8041006a3a1c02380b70e5216840d784f92532031494d80c71d4e14dc7fe8a0b06b63dec898804d009e1e9400988c6809f00042d9803d0e7a07ac02f842f24260252026c5b3117a099c39e863103d6151442e811508b224ea023c00107de17e41cf85a1253101060008fab1f3a010c2fc8058804300041f780410b5a16942c58021073e04c4045402180860082020c00100820fbc00780470abe162c2c685a1090e012c748811e8097000401e803506b20d6c55381e4808f000402083ef0b52010c01a8047093612c2023c00100820fbc2d48043006a1ca4754806901a609242b3848709f216cc5728ee311690106000800f15ae01a42d983ef01a606fc2fc8047202e3eac7d48097013200d421f835d03ca14dc88885a1038a19ac12492b705760d5c57285330081011e00081bf001e2b5c03483ef007a08848658f491ef63d1c01a843f06ba00042fc81bf0b66034c01e81e50a6e44442d081c50cd6092495b82bb06ae2b9405380419dc6231c45e80138862263c1a6862c801f000401e8013001e06fc19f83ef0082013402382211ef60d7401a400f8002004c01e800f07de01040268047009e08847bd8354801f0004028804b043e088402283ed00d2003c009803d016e02ec2458f491ef63d1c0ab8355087e0ebc0398057017a212a02bc00121ea37643ca84e70e85003600680571afa36a42128d3e817b211421880bd00be210205ecd7d1ca62ffc2978c7c817701140bf80b7800216942c58020809f013c01a408980020d0c94280f90b1a022413e85a8815b000487a804b00e602b403380b7108902b6000843d007a23cc05d80ad0a02484c218888c8177239c45e8887017a2c2205bc42f21e6) (ReplayFast.packedGroup 5 0x86000803d030e156445940138002073c12180128037000400885a1000e00f400480030bf2073c4b782430a6e03fc0df84c100d216cc04b80a3012200d474391df06ba09242b383130036002c069812d0246006400f80130042009462b815f1a79009601980610bd2196c5c6807480431dc45b6401f9aa22e940888d52803301e485f8ee30252020c44c40118002000c2fc8009007a090c0038537037e13047d5806b026204dc1f7801b0aca004405181e3075e002c0918017802e01e485f8207044a07a200bc001039e090c0a88013814220cc41d400b839e25bc12180690b6601fc29a867700761a940058da2802300041ee85690b42000c00385f90012073c4b78537098201a401e8157002210f403f91c7004a054417687911ae5004603483dd02ae15a42b2896f0b66003c6308019164e0b2c0088191005900460e781510076211a007c4f105d602ca004c001000e14dc00185f9037e00f400485a1000a15a41ee83e307ca003c7d5806d048e0162007c00d028203f40518324801b000401e819f23be00d2004c001000e14dc00185f9007a16a42b0801307da0e4c5d3814921ae13aa003c001000617e401e819d000e16a42b0858d0012004c3b4816d024203e407d90d7012e3d240e040098002001c2d4858d00d2000c2fc8001007a090c74c807f039e007c6c94007800200f40ce80030bf201a42d0800f00123eac01c824312de001c910877b1e42017401f82850036123c04b80a302fa0ebc7e78017003e0094006818903d242fa003c001007a000c01c824300120e347d5800f033a17e40df8069000e025c0518f191e2a006c1f78011075e15a40ef82a9037642cc21e81770056005a003c001000600e400785f900d216cc01486bb000e0fbc0698020800f000401e803900061a842fc824300123eac007819d07ca39b400081cf00f632d40a885a31b2e001c62940398002000c0048fab0bf200f401c40298002000c0048fab0bf200f401480398f0201642228b8e8053000401483e5000600241c68fab001e00f40ce82430057007c0da40298002000c004838d1f56003c01e819d000a0fbc1218b59013210fc00f81091c0237fc6348cfd0052380a00fc001007a07741e781628013003c01a8001001e168400181bf001202ac02e80a323bd002600080030bf2007c1f2800512de00f42d080d3001e06740df80690b6618dc384800900431ee403d873c803f0004007803d033a000c0df801b00420d74051801e804300d4007c0010b4200f40ce80030bf206fc26080690b660cbc1f183ed00b61da40028fd712de003c2b584510042488479080848043000401e82430e0e)) (q (ReplayFast.packedGroup 4 0xf400280070bf2120480f84cb016e36bc8458f9703aa014c0928639004600c2003c243087a16cc03f896f039e001c004810716a2367c2dc80a50c7602048a888c68013090c00488f311a21bac5a887ac8013090c21a8d9f16aa14f437040078486368405c8daa8007000403485b3007a000c2fc80070a6e00244b781cf001a3a642d4843d0ac2002c1c983ef01a604ac03f8027146622f2005c001001a16a42af8e990012001c29b80030bf206fc260803d001e004488880a300150046000800d0b52003c2af8e990006001c2fc8009007a14dc0df84c1033e002e01a8e870015003e000800d0b5215cc2af8563000600f474c8007001217e44b78537037e130419783ed028a2e9c0a4903901de067c8e38535002a064437e8036801b0004003803d0012000c2fc896f0a6e06fc03485b30b4200341f183ed0726024c934800f0302064403785b90caa42bc5ba400f800200f412181412072005a006c0010b42000c00385f9001225bc01e8537037e01a42d980110036003401080d301be0f9406e81571d72004c043807f0032092c00782490e5a2af483c4013839e03fc0128013003d00967438034801b04b4533800c804300bc1f7401381fe000401e81cf0486130400980211b362ebc0888d96804300044b785b3007a1a9401085591179) (ReplayFast.packedGroup 1 0x1801d08360002001c001007a001400181b2800b000400185ad00d2427c21e85a50b1a162c2b9855f0ac2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25955 : (runProg 6 (evenMask 217) (s25955,get4 s25955 0) p25955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h30 h40 h56 h64 h84 h90 h106 h107 h110 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u87 := (R u23 Z1129 23)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s25955 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4852 u102 102) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5459 u102 102),Z1076,Z1076⟩,⟨Z2247,Z6879,Z2247,Z2247⟩,⟨Z3422,Z7714,Z3422,Z3422⟩⟩,⟨⟨Z247,(R (R Z5007 u78 78) u102 102),Z247,Z247⟩,⟨Z1373,(R Z5632 u112 112),Z1373,Z1373⟩,⟨(R (R Z2607 u118 118) u122 122),Z7036,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3696⟩,⟨⟨Z547,(R (R (R Z5130 u20 20) u84 84) u109 109),Z547,Z547⟩,⟨Z1637,(R (R Z5796 u107 107) u112 112),Z1637,Z1637⟩,⟨(R Z2771 u125 125),(R Z7248 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3996⟩,⟨⟨Z758,(R Z5291 u109 109),Z758,Z758⟩,⟨(R u40 Z1837 40),Z6748,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z3031 57),Z7483,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4883 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5498,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2288,Z6898,Z2288,Z2288⟩,⟨Z3469,(R Z7752 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5061 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1426,(R Z5674 u107 107),Z1426,Z1426⟩,⟨Z2645,Z7068,Z2645,Z2645⟩,Z3757⟩,⟨⟨Z578,(R (R (R Z5159 u20 20) u84 84) u107 107),Z578,Z578⟩,⟨(R u65 Z1695 65),(R Z5828 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u23 Z2834 23) 56),Z7279,(R u56 (R u23 Z2834 23) 56),(R u56 (R u23 Z2834 23) 56)⟩,(R (R Z4092 u78 78) u109 109)⟩,⟨⟨(R Z809 u112 112),(R (R Z5341 u90 90) u102 102),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1871,Z6772,Z1871,Z1871⟩,⟨Z3106,Z7520,Z3106,Z3106⟩,(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4912 u20 20) u78 78) u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5535 u102 102) u112 112),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z6928,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3579,Z7793,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5707,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2666,Z7121,Z2666,Z2666⟩,Z3830⟩,⟨⟨Z594,(R (R Z5178 u20 20) u84 84),Z594,Z594⟩,⟨(R u106 Z1758 106),Z5871,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z7322 u28 28),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨Z882,(R (R Z5385 u90 90) u107 107),Z882,Z882⟩,⟨(R u71 Z2018 71),Z6812,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3234 u64 64),(R Z7594 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4756 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z4958 u78 78) u109 109),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5587 u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),Z6973,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7842,Z3641,Z3641⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5104 u20 20) u84 84) u102 102),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1586,(R (R Z5737 u102 102) u112 112),Z1586,Z1586⟩,⟨(R (R Z2717 u84 84) u120 120),Z7191,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3875⟩,⟨⟨Z657,Z5234,Z657,Z657⟩,⟨(R u40 Z1819 40),Z6589,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2956 121),Z7435,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4328 u102 102)⟩,⟨⟨(R Z967 u84 84),Z5431,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2164 106),(R Z6845 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3335,Z7634,Z3335,Z3335⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4857 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1083,(R Z5475 u107 107),Z1083,Z1083⟩,⟨Z2251,Z6885,Z2251,Z2251⟩,⟨Z3430,(R Z7734 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5023 u78 78) u107 107),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1378,Z5642,Z1378,Z1378⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7043 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3722⟩,⟨⟨Z553,(R (R Z5134 u20 20) u84 84),Z553,Z553⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5801 u107 107) u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u62 Z2781 62),(R Z7256 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4020 u109 109)⟩,⟨⟨Z777,Z5309,Z777,Z777⟩,⟨Z1852,Z6752,Z1852,Z1852⟩,⟨(R u121 Z3045 121),Z7488,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4540 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4888 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5510 u102 102),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R Z2318 u46 46),Z6909,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3489,(R Z7764 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5067 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5680 u109 109) u112 112),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2651,(R Z7072 u28 28),Z2651,Z2651⟩,Z3763⟩,⟨⟨Z582,(R (R (R Z5164 u20 20) u84 84) u107 107),Z582,Z582⟩,⟨(R u65 Z1703 65),(R Z5838 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2863,Z7293,Z2863,Z2863⟩,(R Z4120 u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5355 u90 90) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z6783 u28 28),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7561,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,Z4696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,(R Z5541 u102 102),Z1235,Z1235⟩,⟨Z2461,Z6935,Z2461,Z2461⟩,⟨Z3596,Z7812,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5088 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1499 u125 125),(R (R Z5721 u102 102) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u56 Z2672 56),(R Z7134 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3854⟩,⟨⟨Z598,(R (R Z5183 u20 20) u84 84),Z598,Z598⟩,⟨(R (R Z1787 u3 3) u39 39),Z6043,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7359 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z897,(R (R Z5397 u90 90) u112 112),Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z6819 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,Z7599,Z3257,Z3257⟩,(R (R Z4762 u20 20) u84 84)⟩⟩,⟨⟨⟨Z178,(R Z4967 u78 78),Z178,Z178⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨(R u121 Z2550 121),Z6988,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5109 u20 20) u84 84),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1598,(R Z5742 u102 102),Z1598,Z1598⟩,⟨Z2735,Z7204,Z2735,Z2735⟩,Z3879⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5259 u102 102) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u40 Z1823 40),Z6715,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2963 121),(R Z7445 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4348⟩,⟨⟨(R u23 Z1025 23),Z5437,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6855,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3352,(R Z7649 u28 28),Z3352,Z3352⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4870 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R Z5482 u109 109),Z1103,Z1103⟩,⟨Z2261,Z6889,Z2261,Z2261⟩,⟨Z3443,(R Z7741 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5035 u78 78) u109 109),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1386,(R (R Z5656 u102 102) u112 112),Z1386,Z1386⟩,⟨Z2623,Z7054,Z2623,Z2623⟩,Z3732⟩,⟨⟨Z561,(R (R (R (R Z5141 u20 20) u84 84) u102 102) u112 112),Z561,Z561⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5810 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 Z2789 62),Z7264,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5322 u90 90),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1859,Z6758,Z1859,Z1859⟩,⟨(R u121 Z3057 121),Z7506,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4903,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5516,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2404,Z6916,Z2404,Z2404⟩,⟨Z3563,(R Z7768 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R Z5688 u112 112),Z1447,Z1447⟩,⟨Z2657,Z7079,Z2657,Z2657⟩,Z3780⟩,⟨⟨Z586,(R (R (R Z5168 u20 20) u84 84) u109 109),Z586,Z586⟩,⟨Z1718,(R Z5846 u112 112),Z1718,Z1718⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z7297 u28 28),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5366 u90 90) u102 102) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u102 102) u109 109),Z6797,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R (R Z4733 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4940 u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1248 57),(R Z5558 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2507,Z6942,Z2507,Z2507⟩,⟨Z3616,Z7822,Z3616,Z3616⟩⟩,⟨⟨Z436,(R (R (R Z5093 u20 20) u84 84) u107 107),Z436,Z436⟩,⟨(R u23 Z1558 23),(R (R Z5726 u102 102) u109 109),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2680,Z7151,Z2680,Z2680⟩,Z3861⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5197 u90 90) u102 102),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6357,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u57 Z2941 57),Z7403,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4212 u102 102)⟩,⟨⟨(R Z913 u84 84),Z5419,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6826,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7612,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4773 u102 102)⟩⟩,⟨⟨⟨Z189,(R Z4990 u78 78),Z189,Z189⟩,⟨Z1361,(R Z5604 u102 102),Z1361,Z1361⟩,⟨Z2576,(R Z6998 u28 28),Z2576,Z2576⟩,Z3663⟩,⟨⟨Z522,(R (R (R Z5116 u20 20) u84 84) u102 102),Z522,Z522⟩,⟨(R Z1604 u87 87),(R Z5749 u102 102),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2757,Z7223,Z2757,Z2757⟩,Z3883⟩,⟨⟨(R u71 Z739 71),(R Z5263 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1827,Z6720,Z1827,Z1827⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7451 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4376⟩,⟨⟨Z1054,(R Z5447 u112 112),Z1054,Z1054⟩,⟨Z2191,Z6861,Z2191,Z2191⟩,⟨Z3372,Z7675,Z3372,Z3372⟩,(R Z4838 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4875 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5489 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2268 u42 42),Z6893,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3452,(R Z7746 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R Z5661 u102 102),Z1390,Z1390⟩,⟨Z2640,Z7059,Z2640,Z2640⟩,Z3738⟩,⟨⟨Z574,(R (R (R Z5146 u20 20) u84 84) u102 102),Z574,Z574⟩,⟨(R u1 Z1672 1),(R (R Z5818 u109 109) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2826 56),Z7271,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4068 u78 78)⟩,⟨⟨(R Z805 u78 78),(R (R Z5331 u90 90) u107 107),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1866 u104 104),Z6765,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z3092 u64 64),Z7515,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1184 23),Z5527,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6921,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3569,Z7779,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),Z5696,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2662,Z7101,Z2662,Z2662⟩,Z3806⟩,⟨⟨Z590,(R (R (R Z5173 u20 20) u84 84) u112 112),Z590,Z590⟩,⟨(R u106 Z1740 106),Z5853,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z7308,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,(R (R (R Z4148 u20 20) u84 84) u102 102)⟩,⟨⟨(R u65 Z856 65),(R (R Z5372 u90 90) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1928 40),(R Z6808 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7589 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4952 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5571 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2518 57),Z6953,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z7830,Z3632,Z3632⟩⟩,⟨⟨Z461,(R (R Z5098 u20 20) u84 84),Z461,Z461⟩,⟨(R u23 Z1571 23),(R (R Z5732 u102 102) u112 112),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2700,Z7168,Z2700,Z2700⟩,Z3866⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5218,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1815 u107 107),Z6427,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2946 57),(R Z7413 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4248⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5424 u112 112),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u57 Z2097 57),(R Z6840 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3321,Z7622,Z3321,Z3321⟩,(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4996 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1368,(R Z5623 u107 107),Z1368,Z1368⟩,⟨Z2589,Z7020,Z2589,Z2589⟩,Z3689⟩,⟨⟨(R Z543 u107 107),(R (R Z5122 u20 20) u84 84),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5791 u107 107) u109 109),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7240,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3976 u78 78)⟩,⟨⟨(R u71 Z746 71),(R Z5279 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1831 40),Z6732,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z3021 57),Z7472,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4452⟩,⟨⟨(R Z1070 u87 87),(R (R Z5455 u102 102) u107 107),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2207,Z6867,Z2207,Z2207⟩,⟨Z3380,(R Z7696 u28 28),Z3380,Z3380⟩,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4853 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R Z5460 u102 102),Z1077,Z1077⟩,⟨Z2248,Z6881,Z2248,Z2248⟩,⟨Z3424,Z7727,Z3424,Z3424⟩⟩,⟨⟨Z267,(R (R Z5008 u78 78) u102 102),Z267,Z267⟩,⟨Z1374,(R Z5633 u112 112),Z1374,Z1374⟩,⟨(R (R Z2608 u118 118) u122 122),Z7037,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3716⟩,⟨⟨Z548,(R (R (R Z5131 u20 20) u84 84) u112 112),Z548,Z548⟩,⟨Z1638,(R (R Z5797 u107 107) u112 112),Z1638,Z1638⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7253 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4004⟩,⟨⟨Z770,(R Z5294 u112 112),Z770,Z770⟩,⟨Z1846,Z6749,Z1846,Z1846⟩,⟨(R u57 Z3032 57),Z7484,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4500⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4884 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5502,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R (R Z2293 u107 107) u112 112),Z6899,(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3470,(R Z7753 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,(R Z5676 u107 107),Z1427,Z1427⟩,⟨Z2646,Z7069,Z2646,Z2646⟩,Z3759⟩,⟨⟨Z579,(R (R (R Z5160 u20 20) u84 84) u107 107),Z579,Z579⟩,⟨(R u65 Z1698 65),(R Z5831 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2836,Z7282,Z2836,Z2836⟩,(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R Z5346 u90 90),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z1879,Z6778,Z1879,Z1879⟩,⟨Z3117,Z7521,Z3117,Z3117⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5536 u102 102),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6932,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3589,Z7796,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5718 u102 102) u107 107) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u56 Z2667 56),Z7124,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3833⟩,⟨⟨Z595,(R (R Z5179 u20 20) u84 84),Z595,Z595⟩,⟨(R Z1761 u102 102),Z6029,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u56 Z2891 56),Z7326,(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z884,(R (R Z5389 u90 90) u107 107),Z884,Z884⟩,⟨(R u71 Z2019 71),Z6815,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3254,(R Z7595 u28 28),Z3254,Z3254⟩,(R (R (R Z4757 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4962 u78 78),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5589 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2544 121),Z6976,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,Z7849,Z3642,Z3642⟩⟩,⟨⟨Z493,(R (R (R Z5106 u20 20) u84 84) u107 107),Z493,Z493⟩,⟨Z1589,(R Z5738 u102 102),Z1589,Z1589⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7192 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3876⟩,⟨⟨Z663,(R Z5247 u102 102),Z663,Z663⟩,⟨Z1820,Z6705,Z1820,Z1820⟩,⟨(R u121 Z2957 121),Z7436,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4336 u107 107)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5432 u102 102),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6846 u28 28),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3339,Z7637,Z3339,Z3339⟩,(R Z4802 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4858 u102 102),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1086,(R Z5477 u107 107),Z1086,Z1086⟩,⟨Z2252,Z6886,Z2252,Z2252⟩,⟨Z3433,(R Z7738 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R (R Z5024 u78 78) u107 107),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨Z1379,Z5646,Z1379,Z1379⟩,⟨Z2613,Z7044,Z2613,Z2613⟩,Z3724⟩,⟨⟨Z555,(R (R Z5136 u20 20) u84 84),Z555,Z555⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5802 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7258,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4024 u112 112)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5315 u90 90),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1853,Z6753,Z1853,Z1853⟩,⟨(R u121 Z3046 121),(R Z7491 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4548 u102 102)⟩⟩,⟨⟨⟨Z35,Z4889,Z35,Z35⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5512 u107 107),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R Z2320 u46 46),Z6910,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3498,(R Z7765 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5068 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5681 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2652,Z7073,Z2652,Z2652⟩,Z3775⟩,⟨⟨Z583,(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),Z583,Z583⟩,⟨(R u65 Z1704 65),(R Z5839 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2865,Z7294,Z2865,Z2865⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5356 u90 90) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6789,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R Z3121 u122 122),Z7564,(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4920 u20 20) u78 78) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1239 57),(R (R Z5552 u107 107) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u40 Z2463 40),(R Z6936 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3613,Z7813,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5089 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R (R Z5723 u102 102) u107 107),Z1553,Z1553⟩,⟨Z2674,(R Z7135 u28 28),Z2674,Z2674⟩,Z3858⟩,⟨⟨Z599,(R (R Z5185 u20 20) u84 84),Z599,Z599⟩,⟨(R (R Z1788 u3 3) u39 39),Z6219,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u57 Z2938 57),(R Z7360 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4188 u20 20) u84 84)⟩,⟨⟨Z909,(R (R Z5402 u90 90) u112 112),Z909,Z909⟩,⟨(R u40 Z2041 40),Z6820,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7603,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R (R Z4763 u20 20) u84 84)⟩⟩,⟨⟨⟨Z182,(R (R Z4968 u78 78) u102 102),Z182,Z182⟩,⟨Z1352,Z5597,Z1352,Z1352⟩,⟨(R u121 Z2551 121),(R Z6993 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5110 u20 20) u84 84),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R Z1600 u87 87),(R Z5743 u102 102),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2740,Z7211,Z2740,Z2740⟩,Z3880⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5260 u102 102) u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u40 Z1824 40),Z6716,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7446 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4352⟩,⟨⟨Z1032,Z5438,Z1032,Z1032⟩,⟨(R u106 Z2177 106),Z6856,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3353,(R Z7650 u28 28),Z3353,Z3353⟩,Z4814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4871 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5484 u109 109),Z1105,Z1105⟩,⟨Z2262,Z6890,Z2262,Z2262⟩,⟨Z3445,(R Z7742 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5037 u78 78) u112 112),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1387,(R Z5657 u102 102),Z1387,Z1387⟩,⟨Z2632,Z7055,Z2632,Z2632⟩,Z3733⟩,⟨⟨Z564,(R (R (R Z5142 u20 20) u84 84) u102 102),Z564,Z564⟩,⟨Z1659,(R Z5813 u107 107),Z1659,Z1659⟩,⟨(R u62 Z2790 62),Z7265,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4056 u78 78)⟩,⟨⟨(R Z784 u8 8),(R Z5326 u90 90),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨Z1860,Z6760,Z1860,Z1860⟩,⟨(R u121 Z3059 121),(R Z7512 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5521 u102 102),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2407,Z6918,Z2407,Z2407⟩,⟨Z3564,Z7769,Z3564,Z3564⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1461,(R Z5689 u112 112),Z1461,Z1461⟩,⟨Z2658,Z7081,Z2658,Z2658⟩,Z3789⟩,⟨⟨Z587,(R (R (R Z5170 u20 20) u84 84) u109 109),Z587,Z587⟩,⟨(R Z1734 u42 42),(R Z5848 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2875 u87 87) u120 120),Z7298,(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5367 u90 90) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1922 u102 102) u109 109),Z6799,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7581,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4739 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4941 u78 78) u90 90) u102 102),Z87,Z87⟩,⟨(R u121 Z1274 121),(R (R Z5559 u109 109) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2509 57),Z6948,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,Z7827,Z3618,Z3618⟩⟩,⟨⟨Z440,(R (R (R Z5095 u20 20) u84 84) u112 112),Z440,Z440⟩,⟨Z1560,(R (R Z5728 u102 102) u109 109),Z1560,Z1560⟩,⟨(R u56 Z2683 56),Z7154,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3862⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z5204 u90 90),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1797,(R Z6363 u28 28),Z1797,Z1797⟩,⟨(R u57 Z2942 57),Z7405,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4224 u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5420 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),(R Z6829 u28 28),(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R Z3263 u125 125),Z7615,(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4777 u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4991 u78 78) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1363 u28 28),(R (R Z5618 u107 107) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2581,(R Z6999 u28 28),Z2581,Z2581⟩,Z3665⟩,⟨⟨Z525,(R (R (R Z5118 u20 20) u84 84) u107 107),Z525,Z525⟩,⟨(R Z1605 u87 87),(R Z5752 u102 102),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2758,Z7232,Z2758,Z2758⟩,Z3884⟩,⟨⟨(R u71 Z740 71),(R Z5264 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1828,Z6722,Z1828,Z1828⟩,⟨Z3018,Z7457,Z3018,Z3018⟩,(R Z4380 u102 102)⟩,⟨⟨Z1056,Z5448,Z1056,Z1056⟩,⟨Z2194,Z6863,Z2194,Z2194⟩,⟨Z3373,Z7677,Z3373,Z3373⟩,(R Z4840 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4876 u109 109) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1125 u118 118),(R Z5490 u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u106 Z2282 106),Z6894,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3454,(R Z7747 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5058 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1391,(R Z5662 u102 102),Z1391,Z1391⟩,⟨Z2642,Z7061,Z2642,Z2642⟩,Z3739⟩,⟨⟨Z575,(R (R (R Z5147 u20 20) u84 84) u102 102),Z575,Z575⟩,⟨(R u65 Z1689 65),(R (R Z5819 u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2827 56),Z7272,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R Z4076 u78 78)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5332 u90 90) u109 109),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1867 u104 104),Z6766,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7516,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4908 u20 20) u78 78) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 (R u23 Z1191 23) 56),Z5531,(R u56 (R u23 Z1191 23) 56),(R u56 (R u23 Z1191 23) 56)⟩,⟨(R (R Z2427 u15 15) u39 39),(R Z6922 u28 28),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3570,Z7780,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,Z5701,Z1484,Z1484⟩,⟨Z2663,Z7112,Z2663,Z2663⟩,Z3823⟩,⟨⟨Z591,(R (R (R Z5174 u20 20) u84 84) u112 112),Z591,Z591⟩,⟨(R u106 Z1746 106),Z5856,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 (R u40 Z2884 40) 56),Z7309,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨Z859,(R (R (R Z5382 u90 90) u107 107) u109 109),Z859,Z859⟩,⟨Z1931,Z6809,Z1931,Z1931⟩,⟨Z3211,(R Z7590 u28 28),Z3211,Z3211⟩,(R (R Z4753 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4953 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1280 121),Z5576,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2535 121),(R Z6961 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z7831,Z3633,Z3633⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z5101 u20 20) u84 84),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1580,(R (R Z5733 u102 102) u112 112),Z1580,Z1580⟩,⟨Z2706,(R Z7178 u28 28),Z2706,Z2706⟩,Z3868⟩,⟨⟨(R Z651 u109 109),(R Z5224 u102 102),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1816 u107 107),Z6469,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2947 57),Z7417,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4256 u90 90)⟩,⟨⟨Z958,Z5425,Z958,Z958⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6841 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3323,Z7628,Z3323,Z3323⟩,(R (R Z4790 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5000 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1369,(R Z5624 u107 107),Z1369,Z1369⟩,⟨Z2590,Z7021,Z2590,Z2590⟩,Z3690⟩,⟨⟨(R Z544 u107 107),(R (R Z5126 u20 20) u84 84),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5792 u107 107) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7241,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z5280 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,Z6733,Z1833,Z1833⟩,⟨(R u57 Z3022 57),Z7473,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4464⟩,⟨⟨(R Z1072 u87 87),(R (R Z5456 u102 102) u109 109),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2210,Z6868,Z2210,Z2210⟩,⟨Z3413,Z7698,Z3413,Z3413⟩,Z4847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4854 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R Z5463 u102 102),Z1079,Z1079⟩,⟨Z2249,Z6882,Z2249,Z2249⟩,⟨Z3425,Z7728,Z3425,Z3425⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5011 u78 78) u102 102),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1375,(R Z5636 u112 112),Z1375,Z1375⟩,⟨(R Z2610 u122 122),Z7038,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3718⟩,⟨⟨Z550,(R (R Z5132 u20 20) u84 84),Z550,Z550⟩,⟨Z1640,(R (R Z5798 u107 107) u112 112),Z1640,Z1640⟩,⟨(R u62 Z2777 62),(R Z7254 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4008 u102 102)⟩,⟨⟨Z771,(R Z5297 u112 112),Z771,Z771⟩,⟨Z1847,Z6750,Z1847,Z1847⟩,⟨(R u57 Z3033 57),Z7485,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4524 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4885 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5505,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,⟨Z3471,(R Z7757 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1430,(R Z5678 u107 107),Z1430,Z1430⟩,⟨Z2647,Z7070,Z2647,Z2647⟩,Z3760⟩,⟨⟨Z580,(R (R (R Z5161 u20 20) u84 84) u107 107),Z580,Z580⟩,⟨(R u65 Z1700 65),(R Z5834 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u23 Z2838 23),Z7287,(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R Z4100 u78 78)⟩,⟨⟨Z811,(R (R Z5352 u90 90) u102 102),Z811,Z811⟩,⟨(R (R Z1893 u5 5) u39 39),Z6779,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7528 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,Z4680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5537 u102 102),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6933,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3591,Z7799,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5719 u102 102) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2668,(R Z7128 u28 28),Z2668,Z2668⟩,Z3835⟩,⟨⟨Z596,(R (R Z5181 u20 20) u84 84),Z596,Z596⟩,⟨Z1765,Z6031,Z1765,Z1765⟩,⟨(R u56 (R u40 Z2894 40) 56),(R Z7333 u28 28),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5390 u90 90) u109 109) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2021 71),Z6817,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3255,(R Z7596 u28 28),Z3255,Z3255⟩,(R (R (R Z4759 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4965 u78 78),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R Z1312 u28 28),(R Z5591 u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2547 121),Z6983,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7851,Z3644,Z3644⟩⟩,⟨⟨Z503,(R (R (R Z5107 u20 20) u84 84) u109 109),Z503,Z503⟩,⟨Z1591,(R Z5739 u102 102),Z1591,Z1591⟩,⟨Z2719,Z7195,Z2719,Z2719⟩,Z3877⟩,⟨⟨(R Z673 u30 30),(R Z5251 u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1821,Z6713,Z1821,Z1821⟩,⟨(R u121 Z2961 121),Z7437,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4340 u109 109)⟩,⟨⟨(R Z969 u87 87),(R Z5434 u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6847 u28 28),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3341,(R Z7646 u28 28),Z3341,Z3341⟩,(R Z4804 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4868 u107 107) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z5480 u107 107),Z1088,Z1088⟩,⟨Z2259,Z6887,Z2259,Z2259⟩,⟨Z3439,(R Z7739 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z5028 u78 78) u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1381,(R (R Z5654 u102 102) u107 107),Z1381,Z1381⟩,⟨Z2619,Z7049,Z2619,Z2619⟩,Z3725⟩,⟨⟨Z557,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),Z557,Z557⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5803 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7261,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4028⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R Z5316 u90 90) u102 102),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1854,(R Z6754 u28 28),Z1854,Z1854⟩,⟨(R u121 Z3048 121),(R Z7502 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4592 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4897,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5514 u112 112),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2401,Z6911,Z2401,Z2401⟩,⟨Z3505,(R Z7766 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5072 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5686 u109 109),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2655,Z7075,Z2655,Z2655⟩,Z3776⟩,⟨⟨Z584,(R (R (R Z5166 u20 20) u84 84) u109 109),Z584,Z584⟩,⟨Z1706,(R Z5842 u112 112),Z1706,Z1706⟩,⟨Z2868,Z7295,Z2868,Z2868⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5357 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1909,Z6794,Z1909,Z1909⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7568 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4926 u78 78) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1242 57),(R Z5553 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u40 Z2472 40),Z6937,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3614,Z7815,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5090 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,(R (R Z5724 u102 102) u107 107),Z1554,Z1554⟩,⟨(R u56 Z2677 56),Z7141,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3859⟩,⟨⟨Z609,(R (R Z5186 u20 20) u84 84),Z609,Z609⟩,⟨(R Z1789 u3 3),Z6245,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u57 Z2939 57),Z7400,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4196⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5403 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6822,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7604,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R (R Z4764 u20 20) u84 84)⟩⟩,⟨⟨⟨Z185,(R Z4978 u78 78),Z185,Z185⟩,⟨Z1355,(R Z5602 u102 102),Z1355,Z1355⟩,⟨Z2560,(R Z6995 u28 28),Z2560,Z2560⟩,Z3651⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5114 u20 20) u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1601 u87 87),(R Z5746 u102 102),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2741,(R Z7217 u28 28),Z2741,Z2741⟩,Z3881⟩,⟨⟨(R u71 Z733 71),(R (R Z5261 u102 102) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u40 Z1825 40),Z6717,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7449 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4356⟩,⟨⟨(R u23 Z1034 23),Z5439,(R u23 Z1034 23),(R u23 Z1034 23)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6859,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3355,Z7654,Z3355,Z3355⟩,Z4820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4872 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,(R Z5487 u109 109),Z1108,Z1108⟩,⟨(R Z2264 u42 42),(R Z6891 u28 28),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3446,(R Z7744 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5041 u78 78) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,(R Z5658 u102 102),Z1388,Z1388⟩,⟨Z2634,Z7056,Z2634,Z2634⟩,Z3735⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5143 u20 20) u84 84) u102 102),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1663 1),(R Z5816 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2792 62),Z7266,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨Z790,(R Z5328 u90 90),Z790,Z790⟩,⟨Z1864,Z6761,Z1864,Z1864⟩,⟨(R Z3069 u107 107),Z7513,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5523 u107 107),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2413,Z6919,Z2413,Z2413⟩,⟨Z3566,Z7772,Z3566,Z3566⟩⟩,⟨⟨Z387,(R (R (R Z5076 u20 20) u84 84) u90 90),Z387,Z387⟩,⟨(R Z1469 u30 30),(R Z5691 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2660,Z7084,Z2660,Z2660⟩,Z3801⟩,⟨⟨Z588,(R (R (R Z5171 u20 20) u84 84) u109 109),Z588,Z588⟩,⟨Z1735,(R Z5849 u112 112),Z1735,Z1735⟩,⟨(R (R Z2876 u87 87) u120 120),Z7300,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5368 u90 90) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u109 109),Z6802,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7582,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4744 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4943 u78 78) u90 90) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5562 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2512 57),Z6950,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,Z7828,Z3619,Z3619⟩⟩,⟨⟨Z446,(R (R Z5096 u20 20) u84 84),Z446,Z446⟩,⟨(R u23 Z1564 23),(R (R Z5730 u102 102) u109 109),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2694,Z7157,Z2694,Z2694⟩,Z3863⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5211 u102 102),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R Z1813 u107 107),Z6389,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2944 57),Z7407,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4232⟩,⟨⟨(R Z915 u90 90),(R Z5422 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2083,Z6835,Z2083,Z2083⟩,⟨Z3317,Z7617,Z3317,Z3317⟩,Z4778⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4993 u78 78) u107 107),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1364 u28 28),(R Z5619 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2582,(R Z7000 u28 28),Z2582,Z2582⟩,Z3666⟩,⟨⟨Z540,(R (R (R Z5120 u20 20) u84 84) u112 112),Z540,Z540⟩,⟨Z1606,(R (R (R Z5789 u107 107) u109 109) u112 112),Z1606,Z1606⟩,⟨Z2761,(R Z7238 u28 28),Z2761,Z2761⟩,Z3885⟩,⟨⟨(R u71 Z742 71),(R Z5267 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1829 40),Z6724,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z3019 57),Z7458,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4408⟩,⟨⟨Z1058,Z5449,Z1058,Z1058⟩,⟨Z2196,Z6865,Z2196,Z2196⟩,⟨Z3375,Z7683,Z3375,Z3375⟩,(R Z4841 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4877 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5493 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u106 Z2283 106),Z6895,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3456,(R Z7750 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5059 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R (R Z5672 u107 107) u109 109),Z1392,Z1392⟩,⟨Z2643,Z7064,Z2643,Z2643⟩,Z3753⟩,⟨⟨Z576,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z576,Z576⟩,⟨(R u65 Z1692 65),(R (R Z5821 u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2830 56),Z7274,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4080 u78 78) u102 102)⟩,⟨⟨(R (R Z807 u78 78) u112 112),(R (R Z5333 u90 90) u112 112),(R (R Z807 u78 78) u112 112),(R (R Z807 u78 78) u112 112)⟩,⟨(R Z1869 u104 104),Z6767,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7518,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 Z1197 56),(R (R Z5533 u102 102) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z6923,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3572,Z7781,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1487,Z5703,Z1487,Z1487⟩,⟨Z2664,(R Z7118 u28 28),Z2664,Z2664⟩,Z3827⟩,⟨⟨Z592,(R (R (R Z5176 u20 20) u84 84) u112 112),Z592,Z592⟩,⟨(R u106 Z1752 106),Z5859,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u56 Z2885 56),Z7312,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨Z864,(R (R (R Z5383 u90 90) u107 107) u112 112),Z864,Z864⟩,⟨(R u40 Z1937 40),Z6810,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z3232 u64 64),(R Z7591 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4754 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4954 u78 78),Z141,Z141⟩,⟨(R Z1282 u90 90),Z5580,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2538 121),Z6965,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,Z7837,Z3635,Z3635⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z5102 u20 20) u84 84),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1583,(R (R Z5734 u102 102) u112 112),Z1583,Z1583⟩,⟨(R (R Z2714 u84 84) u120 120),Z7188,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3873⟩,⟨⟨Z653,(R Z5227 u109 109),Z653,Z653⟩,⟨(R Z1817 u107 107),Z6471,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2948 57),Z7421,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4308 u90 90)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5426,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6842 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3326,Z7630,Z3326,Z3326⟩,(R (R Z4792 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5003 u78 78) u102 102) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1370,(R Z5626 u109 109),Z1370,Z1370⟩,⟨Z2596,Z7031,Z2596,Z2596⟩,Z3691⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5127 u20 20) u84 84) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5794 u107 107) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7244,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z3988 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5284 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1835 40),(R Z6738 u28 28),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u57 Z3029 57),Z7475,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4472 u102 102)⟩,⟨⟨(R Z1073 u87 87),(R (R Z5457 u102 102) u112 112),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2212,Z6871,Z2212,Z2212⟩,⟨Z3415,Z7701,Z3415,Z3415⟩,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4855 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R (R Z5474 u107 107) u112 112),Z1082,Z1082⟩,⟨Z2250,Z6884,Z2250,Z2250⟩,⟨Z3427,Z7729,Z3427,Z3427⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R Z5022 u78 78) u107 107) u112 112),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1376,(R Z5637 u112 112),Z1376,Z1376⟩,⟨(R (R Z2611 u118 118) u122 122),Z7041,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3719⟩,⟨⟨Z551,(R (R Z5133 u20 20) u84 84),Z551,Z551⟩,⟨Z1649,(R (R Z5800 u107 107) u112 112),Z1649,Z1649⟩,⟨(R u62 Z2780 62),(R Z7255 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4016 u107 107)⟩,⟨⟨Z774,Z5303,Z774,Z774⟩,⟨Z1848,Z6751,Z1848,Z1848⟩,⟨(R u57 Z3034 57),Z7486,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4532 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4887 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5509,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R Z2316 u46 46),Z6906,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3472,(R Z7763 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1439,(R Z5679 u107 107),Z1439,Z1439⟩,⟨Z2649,Z7071,Z2649,Z2649⟩,Z3762⟩,⟨⟨Z581,(R (R (R Z5163 u20 20) u84 84) u107 107),Z581,Z581⟩,⟨(R u65 Z1701 65),(R Z5837 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2862,Z7289,Z2862,Z2862⟩,(R Z4108 u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z5354 u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6782,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7529 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5538 u102 102),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u40 Z2459 40),Z6934,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3595,Z7800,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5720 u102 102) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u56 Z2671 56),(R Z7133 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3837⟩,⟨⟨Z597,(R (R Z5182 u20 20) u84 84),Z597,Z597⟩,⟨Z1773,Z6041,Z1773,Z1773⟩,⟨(R u56 (R u40 Z2897 40) 56),Z7337,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R (R Z5396 u90 90) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2022 71),Z6818,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3256,Z7598,Z3256,Z3256⟩,(R (R (R Z4761 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4966 u78 78),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5592,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2548 121),Z6985,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7852,Z3645,Z3645⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R (R Z5108 u20 20) u84 84) u112 112),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1592,(R Z5741 u102 102),Z1592,Z1592⟩,⟨Z2731,Z7198,Z2731,Z2731⟩,Z3878⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5254,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1822,Z6714,Z1822,Z1822⟩,⟨(R u121 Z2962 121),Z7440,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4344 u112 112)⟩,⟨⟨Z1023,(R Z5436 u112 112),Z1023,Z1023⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6849,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3351,(R Z7648 u28 28),Z3351,Z3351⟩,(R Z4806 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4869 u107 107) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1098 u30 30),(R (R Z5481 u109 109) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2260,Z6888,Z2260,Z2260⟩,⟨Z3441,(R Z7740 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5032 u78 78) u109 109),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1384,(R (R Z5655 u102 102) u109 109),Z1384,Z1384⟩,⟨Z2620,Z7053,Z2620,Z2620⟩,Z3729⟩,⟨⟨Z559,(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),Z559,Z559⟩,⟨(R Z1657 u128 128),(R Z5806 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7262,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4036⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R (R Z5318 u90 90) u107 107),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1858,Z6756,Z1858,Z1858⟩,⟨(R u121 Z3055 121),Z7503,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4596 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4900,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5515,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2402,Z6913,Z2402,Z2402⟩,⟨Z3528,(R Z7767 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5687 u112 112),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2656,Z7078,Z2656,Z2656⟩,Z3778⟩,⟨⟨Z585,(R (R (R Z5167 u20 20) u84 84) u109 109),Z585,Z585⟩,⟨Z1712,(R Z5843 u112 112),Z1712,Z1712⟩,⟨(R (R Z2873 u87 87) u120 120),Z7296,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6795,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7572,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4933 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1245 57),(R Z5554 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6939,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3615,Z7821,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5091 u20 20) u84 84) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,(R (R (R Z5725 u102 102) u109 109) u112 112),Z1557,Z1557⟩,⟨(R u56 Z2678 56),Z7149,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3860⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5189 u20 20) u84 84),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1790 u3 3) u39 39),Z6281,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u57 Z2940 57),(R Z7401 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4208⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5414 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6823,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7606,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R (R Z4767 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4979 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1358,(R Z5603 u102 102),Z1358,Z1358⟩,⟨Z2570,(R Z6997 u28 28),Z2570,Z2570⟩,Z3661⟩,⟨⟨Z520,(R (R Z5115 u20 20) u84 84),Z520,Z520⟩,⟨(R Z1603 u87 87),(R Z5748 u102 102),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2744,Z7221,Z2744,Z2744⟩,Z3882⟩,⟨⟨(R u71 Z736 71),(R Z5262 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1826,Z6719,Z1826,Z1826⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7450 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4364⟩,⟨⟨(R u23 Z1038 23),(R Z5445 u107 107),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6860,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3359,Z7674,Z3359,Z3359⟩,(R Z4827 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4874 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z5488 u112 112),Z1114,Z1114⟩,⟨Z2267,Z6892,Z2267,Z2267⟩,⟨Z3449,(R Z7745 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z320 71),(R Z5050 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,(R Z5659 u102 102),Z1389,Z1389⟩,⟨Z2635,(R Z7058 u28 28),Z2635,Z2635⟩,Z3737⟩,⟨⟨Z573,(R (R (R Z5144 u20 20) u84 84) u102 102),Z573,Z573⟩,⟨(R u1 Z1666 1),(R (R Z5817 u109 109) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z7268,Z2825,Z2825⟩,(R Z4064 u78 78)⟩,⟨⟨Z801,(R (R Z5329 u90 90) u102 102),Z801,Z801⟩,⟨(R Z1865 u104 104),Z6764,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z3071,Z7514,Z3071,Z3071⟩,(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R Z5525 u112 112),Z1182,Z1182⟩,⟨(R (R Z2425 u15 15) u39 39),Z6920,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3568,Z7778,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),(R Z5692 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2661,(R Z7097 u28 28),Z2661,Z2661⟩,Z3803⟩,⟨⟨Z589,(R (R (R Z5172 u20 20) u84 84) u112 112),Z589,Z589⟩,⟨(R Z1738 u42 42),(R Z5852 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2877 u87 87),Z7303,(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R (R (R Z4146 u20 20) u84 84) u102 102)⟩,⟨⟨(R u65 Z854 65),(R (R Z5369 u90 90) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1925 40),Z6806,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 Z3181 62),(R Z7588 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4946 u78 78) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5565 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2515 57),Z6951,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3620,Z7829,Z3620,Z3620⟩⟩,⟨⟨Z452,(R (R Z5097 u20 20) u84 84),Z452,Z452⟩,⟨Z1566,(R (R Z5731 u102 102) u109 109),Z1566,Z1566⟩,⟨Z2695,Z7167,Z2695,Z2695⟩,Z3864⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5215 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1814,Z6425,Z1814,Z1814⟩,⟨(R u57 Z2945 57),Z7408,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4240⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5423 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R Z6839 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z7621,Z3319,Z3319⟩,Z4780⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4995 u78 78) u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1365 u28 28),(R Z5620 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2586,Z7015,Z2586,Z2586⟩,Z3670⟩,⟨⟨(R Z541 u107 107),(R (R Z5121 u20 20) u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1614,(R (R Z5790 u107 107) u109 109),Z1614,Z1614⟩,⟨Z2764,Z7239,Z2764,Z2764⟩,Z3886⟩,⟨⟨(R u71 Z745 71),(R (R Z5278 u107 107) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 Z1830 40),Z6731,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z3020 57),Z7467,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4416⟩,⟨⟨Z1067,Z5453,Z1067,Z1067⟩,⟨Z2198,Z6866,Z2198,Z2198⟩,⟨Z3376,(R Z7695 u28 28),Z3376,Z3376⟩,(R Z4842 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4882 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5494,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u106 Z2284 106),Z6897,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3458,(R Z7751 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5060 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,(R (R Z5673 u107 107) u112 112),Z1393,Z1393⟩,⟨Z2644,Z7067,Z2644,Z2644⟩,Z3754⟩,⟨⟨Z577,(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112),Z577,Z577⟩,⟨(R u65 Z1694 65),(R (R Z5822 u109 109) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u23 Z2832 23) 56),Z7277,(R u56 (R u23 Z2832 23) 56),(R u56 (R u23 Z2832 23) 56)⟩,(R (R Z4088 u78 78) u107 107)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5339 u90 90),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R Z1870 u104 104),(R Z6769 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7519,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4910 u20 20) u78 78) u84 84) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1222,(R (R Z5534 u102 102) u109 109),Z1222,Z1222⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6925,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3575,Z7791,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,Z5704,Z1490,Z1490⟩,⟨Z2665,Z7119,Z2665,Z2665⟩,Z3829⟩,⟨⟨Z593,(R (R (R Z5177 u20 20) u84 84) u112 112),Z593,Z593⟩,⟨(R u106 Z1753 106),Z5868,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7316,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨Z873,(R (R Z5384 u90 90) u107 107),Z873,Z873⟩,⟨(R u71 Z2016 71),Z6811,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3233 u64 64),(R Z7593 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4755 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R Z4955 u78 78) u102 102),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1296,Z5583,Z1296,Z1296⟩,⟨(R u121 Z2541 121),Z6969,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3637,Z7838,Z3637,Z3637⟩⟩,⟨⟨(R u106 Z481 106),(R (R Z5103 u20 20) u84 84),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1585,(R (R Z5736 u102 102) u112 112),Z1585,Z1585⟩,⟨(R (R Z2715 u84 84) u120 120),Z7190,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3874⟩,⟨⟨Z654,Z5231,Z654,Z654⟩,⟨Z1818,(R Z6555 u28 28),Z1818,Z1818⟩,⟨(R u121 Z2955 121),Z7428,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4316⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5429,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z6844 u28 28),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3333,Z7631,Z3333,Z3333⟩,Z4799⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5006 u78 78) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,(R Z5628 u109 109),Z1372,Z1372⟩,⟨Z2602,Z7032,Z2602,Z2602⟩,Z3692⟩,⟨⟨Z546,(R (R (R Z5129 u20 20) u84 84) u107 107),Z546,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5795 u107 107) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7247,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3992⟩,⟨⟨(R u71 Z751 71),(R (R Z5285 u109 109) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1836 40),Z6744,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z3030 57),Z7476,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4484 u109 109)⟩,⟨⟨(R Z1075 u87 87),(R Z5458 u102 102),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2242,Z6878,Z2242,Z2242⟩,⟨Z3420,Z7708,Z3420,Z3420⟩,(R (R Z4850 u102 102) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25955 ok25955)
