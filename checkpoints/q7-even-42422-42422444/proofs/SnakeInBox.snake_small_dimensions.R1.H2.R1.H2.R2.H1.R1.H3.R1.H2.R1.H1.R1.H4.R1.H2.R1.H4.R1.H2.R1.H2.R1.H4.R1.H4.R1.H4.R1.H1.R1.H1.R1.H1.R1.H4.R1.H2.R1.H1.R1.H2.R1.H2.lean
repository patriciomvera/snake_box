import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s36954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126452897726475) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 123157785968736) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465223) (lf 828744803935240200) (lf 5436465223) (lf 5436465223)) (node (lf 16175194345) (lf 101166210383910) (lf 16175194345) (lf 16175194345))) (node (node (lf 83572548509830) (lf 17046757502) (lf 83572548509830) (lf 83572548509830)) (node (lf 12550791331) (lf 131955086458956) (lf 12550791331) (lf 12550791331)) (node (lf 14430134471) (lf 7453376393276635529224) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884026638398) (lf 1071965570347876420) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3422740499) (lf 1117024658043895920) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612375) (lf 720657308803399700) (lf 140202699612375) (lf 140202699612375)) (lf 3178785)) (node (node (lf 10268893321) (lf 16644276344) (lf 10268893321) (lf 10268893321)) (node (lf 55531042021443) (lf 9150593983432754987092) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 7305631313796454940698) (lf 131407143526567) (lf 131407143526567)) (lf 3473755))) (node (node (node (lf 1204359) (lf 1116976279532273688) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 1080987067414872160) (lf 12013838499) (lf 12013838499)) (node (lf 53331750363153) (lf 7010483398720960593928) (lf 53331750363153) (lf 53331750363153)) (node (lf 1666396739890462770) (lf 855785096081817648) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552835717) (lf 131953878499339) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 128657222615126) (lf 4228259887) (lf 4228259887)) (node (lf 16711868629) (lf 6124985642184786214924) (lf 16711868629) (lf 16711868629)) (node (lf 3162371) (lf 1071984268622544976) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657363) (lf 100065759117336) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297241) (lf 1080981570796257366) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321377) (lf 127555698065428) (lf 15101321377) (lf 15101321377)) (lf 3211569)) (node (node (lf 102814874558611) (lf 139649520484392) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217785703672605851654) (lf 9371981935014948159574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 828753601639006240) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506533))) (node (node (node (lf 4630814725) (lf 117656804573224) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 131953610063926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 7305658325498614562824) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 909831590682116158) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 1080980467862077524) (lf 1302673) (lf 1302673)) (node (lf 3288719401) (lf 139653010145376) (lf 3288719401) (lf 3288719401)) (node (lf 52232909840411) (lf 7305604284502109274124) (lf 52232909840411) (lf 52232909840411)) (lf 3260681)) (node (node (lf 47830836387863) (lf 1080947480969412632) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732696719070564040734) (lf 1026943867054456904) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789635) (lf 8191048005539336503318) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 86321998758028) (lf 125351037042728) (lf 86321998758028) (lf 86321998758028)) (node (lf 1477224663142137864) (lf 9371999954911015813216) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 130857656139978) (lf 1071957877122252832) (lf 130857656139978) (lf 130857656139978)) (lf 3441009))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 14227767368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 186922681647172) (lf 909828288926007304) (lf 186922681647172) (lf 186922681647172)) (node (lf 25233924214) (lf 936859785516154954) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436219409) (lf 1080983764853276683) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 918836590779400246) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034775) (lf 936849886958714892) (lf 53332690034775) (lf 53332690034775)) (lf 3227925)) (node (node (lf 7896026205551489900678) (lf 136349911810088) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 401441) (lf 8412679180088710447180) (lf 401441) (lf 401441)) (node (lf 15571132580) (lf 936849887629803542) (lf 15571132580) (lf 15571132580)) (lf 3490125)) (node (node (lf 14966595743) (lf 14362706006) (lf 14966595743) (lf 14966595743)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 8781587015776552484896) (lf 132507192058031) (lf 132507192058031)) (lf 3187075)))) (node (node (node (node (lf 548869) (lf 83565568262155) (lf 548869) (lf 548869)) (node (lf 725166411895472272) (lf 136351925502072) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6375989323) (lf 8191029983444245594120) (lf 6375989323) (lf 6375989323)) (node (lf 16175194289) (lf 999900283486847014) (lf 16175194289) (lf 16175194289))) (node (node (lf 1155085) (lf 954863185621057590) (lf 1155085) (lf 1155085)) (node (lf 102266259734690) (lf 119860995244116) (lf 102266259734690) (lf 102266259734690)) (node (lf 14967038103) (lf 8781541966586139164680) (lf 14967038103) (lf 14967038103)) (node (lf 140204310388959) (lf 127558247759940) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10403094675) (lf 10470227992) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 9372062982216054931510) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708973726) (lf 828753600833699860) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326241)) (node (node (lf 10805780629) (lf 123155772080200) (lf 10805780629) (lf 10805780629)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 101165405077530) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 1597587) (lf 1278087) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 1117021361992040554) (lf 15235080355) (lf 15235080355)) (node (lf 101553901350691461298454544) (lf 7674566185375712411656) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 936849889374634032) (lf 1859795) (lf 1859795))) (node (node (lf 918828891648401540) (lf 126452897726536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600047) (lf 123159932829786) (lf 7449600047) (lf 7449600047)) (node (lf 16711868569) (lf 666609715228344332) (lf 16711868569) (lf 16711868569)) (lf 3260675)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (node (lf 136351858475160) (lf 1144037463137697888) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843409) (lf 1071938082557165588) (lf 1843409) (lf 1843409)) (lf 3359031)) (node (node (lf 120409073901723) (lf 13690830888) (lf 120409073901723) (lf 120409073901723)) (node (lf 127008023044291) (lf 8486511200076538052698) (lf 127008023044291) (lf 127008023044291)) (node (lf 136355549880550) (lf 1044926383752790048) (lf 136355549880550) (lf 136355549880550)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 136348502523944) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 13691732044) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107586579) (lf 1044926382142177288) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 1071961177267748926) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 1026938369496236043) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795094032) (lf 136354743648356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558295504352788506) (lf 6493974566855176880140) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195149)) (node (node (lf 84023517546408279848181766) (lf 9150503878454858579992) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200551866527) (lf 1053968763756265544) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007331) (lf 7305631311597431685142) (lf 15504007331) (lf 15504007331)) (lf 3293511)) (node (node (lf 2214846487) (lf 1117004865827602472) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 8855491123045232099428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929839) (lf 891800691847757856) (lf 62129856929839) (lf 62129856929839)) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 15033491552) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 15301640264) (lf 22542605918217) (lf 22542605918217)) (node (lf 186922681532436) (lf 1071957875511640072) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130745) (lf 127557308973136) (lf 16712130745) (lf 16712130745))) (node (node (lf 14026940557) (lf 1035951068658057312) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1026922981836488758) (lf 12550824083) (lf 12550824083)) (node (lf 53332690001999) (lf 891789696731480076) (lf 53332690001999) (lf 53332690001999)) (lf 3227927)) (node (node (lf 13745439023113) (lf 12215091254) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 65427854647335) (lf 8191210135125922136086) (lf 65427854647335) (lf 65427854647335)) (lf 3260753)) (node (node (lf 12819095703) (lf 15436447846) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 5534689829625983565832) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374758) (lf 1044931881579446308) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 83567715745803) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 1008918478260535372) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449862223) (lf 7305604282303086018568) (lf 7449862223) (lf 7449862223)) (node (lf 132506789224625) (lf 891803990382641190) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1207006482650996746) (lf 1035927978913873974) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 128655344124066) (lf 128657088397396) (lf 128655344124066) (lf 128655344124066)) (node (lf 122609976631495) (lf 1044949471886704648) (lf 122609976631495) (lf 122609976631495)) (node (lf 1148553160883421374) (lf 1044949476047454278) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013723795) (lf 1144000077460652056) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 139650460008520) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 7010555462912068419604) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 12416458905) (lf 1080976071224852556) (lf 12416458905) (lf 12416458905)) (node (lf 97926681115941660810297348) (lf 8486484176279750525014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8781695141208057757862) (lf 7674701303260138422298) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440993))) (node (node (node (lf 872488965) (lf 123155772399712) (lf 872488965) (lf 872488965)) (node (lf 55528088969251) (lf 112162400469046) (lf 55528088969251) (lf 55528088969251)) (node (lf 132506252353681) (lf 7305649318299359805448) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 936845484885573680) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 963882479503720524) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 131956025983066) (lf 16040468655) (lf 16040468655)) (node (lf 16711950489) (lf 8191020978444014092300) (lf 16711950489) (lf 16711950489)) (lf 3449251)) (node (node (lf 7822122132367603810436) (lf 125354526933016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015911276699) (lf 1144050657277231224) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 1044943975133790228) (lf 1859683) (lf 1859683)) (lf 3244351)) (node (node (lf 981886983952621714) (lf 15301640232) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1035945575395639430) (lf 9371972930014716657754) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 199018987479138) (lf 7305703374689027883040) (lf 199018987479138) (lf 199018987479138)) (lf 3457387))) (node (node (node (lf 1105927) (lf 1409035) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 15033909344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916691) (lf 792708305771692040) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 122058139484228) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731789) (lf 1117010364392734806) (lf 2214731789) (lf 2214731789)) (node (lf 131953275027628) (lf 136354877866086) (lf 131953275027628) (lf 131953275027628)) (node (lf 122610245001371) (lf 828759097855049740) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 100615985504407) (lf 8486529178191163850776) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019321196298414) (lf 1117021358502264904) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876069) (lf 7010555464011580047382) (lf 1876069) (lf 1876069)) (lf 3490121)) (node (node (lf 4228112411) (lf 1080987063388209192) (lf 4228112411) (lf 4228112411)) (node (lf 129206375243971) (lf 5460866824533992112136) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438291503) (lf 1071944679626932256) (lf 69826438291503) (lf 69826438291503)) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 15435874315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333088032240467976) (lf 16643981384) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 52232641470487) (lf 7674701293364533772296) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712016057) (lf 130857454469230) (lf 16712016057) (lf 16712016057))) (node (node (lf 11879587985) (lf 1117015861950873696) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 1080963973643829302) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 8781541968785162420236) (lf 69825364451415) (lf 69825364451415)) (lf 3424537)) (node (node (lf 88520954929301) (lf 14228357204) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624729795) (lf 9371954907919625748556) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 1071939182068793366) (lf 128108608643239) (lf 128108608643239)) (lf 3473749)) (node (node (lf 1318945) (lf 17047060606) (lf 1318945) (lf 1318945)) (node (lf 1495239061920055308) (lf 828743704423596040) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1144045712696983726) (lf 127555698196516) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 981868290710913048) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 981902378054402134) (lf 3422871587) (lf 3422871587)) (node (lf 53331750395977) (lf 6051252706886319079432) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 7674737338654227218470) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 112162668904459) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 119861129461846) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068439) (lf 5534689831825006821388) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040049) (lf 1071984267951456326) (lf 2040049) (lf 2040049))) (node (node (lf 7748434236364146507923) (lf 1008889885857480728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1117004870257147980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457250336) (lf 8191147083631627206676) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375401)) (node (node (lf 1270031589404983306) (lf 1144037461124431968) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 56630151028807) (lf 9150593984532266614870) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404901) (lf 1044949473094664218) (lf 132506789404901) (lf 132506789404901)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 100059182333963) (lf 1409392645) (lf 1409392645)) (node (lf 94569074278532) (lf 123157516910646) (lf 94569074278532) (lf 94569074278532)) (node (lf 1080987069898653840) (lf 6494001586253917896712) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147447) (lf 1044943977012838448) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 1080976068271767563) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 136354475983000) (lf 6493929530858903093260) (lf 136354475983000) (lf 136354475983000)) (lf 3383707)) (node (node (lf 954848893111279748) (lf 136349643374616) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1564735) (lf 1117009263874179144) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 8781587009179482718228) (lf 6913024067) (lf 6913024067)) (lf 3178821)) (node (node (lf 88521223348365) (lf 16643981352) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120437257) (lf 9372063002007264231514) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 909828290536620064) (lf 131407411962059) (lf 131407411962059)) (lf 3309935))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 16107651184) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569923) (lf 1044931879700398088) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 936857586492899398) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473609) (lf 1008926169741606923) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 139653681234026) (lf 1466419) (lf 1466419)) (node (lf 122060489179290) (lf 855785093665898508) (lf 122060489179290) (lf 122060489179290)) (lf 3293455)) (node (node (lf 118209782210711) (lf 11544002600) (lf 118209782210711) (lf 118209782210711)) (node (lf 9371806279240076607646) (lf 1144050653250650184) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 128108474425509) (lf 855785094336987158) (lf 128108474425509) (lf 128108474425509)) (lf 3342667)) (node (node (lf 6375858207) (lf 1523884) (lf 6375858207) (lf 6375858207)) (node (lf 128656552321218) (lf 828739306377019400) (lf 128656552321218) (lf 128656552321218)) (node (lf 132507192090855) (lf 1044943975939096608) (lf 132507192090855) (lf 132507192090855)) (lf 3449251))) (node (node (node (lf 684626317392527492) (lf 16107233392) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772016813) (lf 119860458373196) (lf 15772016813) (lf 15772016813)) (node (lf 12618104422856248672326) (lf 936823494653018120) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826438225983) (lf 1044943977952362558) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 1080989262411497483) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503480342) (lf 9150503894947532996662) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105785658223678075989245982) (lf 6493929535256949604372) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244315)) (node (node (lf 88520954929289) (lf 15302099044) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235375299) (lf 9150666036628746534988) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 8781541974282720559126) (lf 135805324288199) (lf 135805324288199)) (lf 3490135)) (node (node (lf 6509830169) (lf 12483657800) (lf 6509830169) (lf 6509830169)) (node (lf 114362968260748) (lf 8191020976244990836744) (lf 114362968260748) (lf 114362968260748)) (node (lf 202317723713584) (lf 1044957170347261988) (lf 202317723713584) (lf 202317723713584)) (lf 100064618266635))))) (node (node (node (node (node (lf 90117) (lf 131950455947275) (lf 90117) (lf 90117)) (node (lf 88521223381137) (lf 126456320852070) (lf 88521223381137) (lf 88521223381137)) (node (lf 6376005711) (lf 675614715459846152) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 891813892429758502) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 106507) (lf 17046683659) (lf 106507) (lf 106507)) (node (lf 15772016803) (lf 136353133035596) (lf 15772016803) (lf 15772016803)) (node (lf 14430134423) (lf 7674737322161552801800) (lf 14430134423) (lf 14430134423)) (node (lf 17114783983) (lf 127556905418820) (lf 17114783983) (lf 17114783983))) (node (node (lf 5570224147) (lf 1144046255808168048) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 9150593966940080570422) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245099679) (lf 7305631310497920057364) (lf 122610245099679) (lf 122610245099679)) (lf 3211553)) (node (node (lf 12416393367) (lf 17046929534) (lf 12416393367) (lf 12416393367)) (node (lf 46734412161093) (lf 9371954912317672259668) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 7674566195271317061658) (lf 127008828350631) (lf 127008828350631)) (lf 3490139))) (node (node (node (lf 1335431) (lf 1143997877296545816) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 1117015864433901664) (lf 15235063971) (lf 15235063971)) (node (lf 101553310987325458780586000) (lf 720650711733633032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 101166881472560) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 116557292929096) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 131955757547606) (lf 7449485359) (lf 7449485359)) (node (lf 14430150809) (lf 6493920523659648335884) (lf 14430150809) (lf 14430150809)) (node (lf 3187075) (lf 1071984269562069086) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235091) (lf 12483493912) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416630936) (lf 1144034164602814554) (lf 12416630936) (lf 12416630936)) (node (lf 15101321425) (lf 891794094777991188) (lf 15101321425) (lf 15101321425)) (lf 3244337)) (node (node (lf 120407060603027) (lf 12214255656) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821732469624815622) (lf 8855491115348650704982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465828) (lf 747685503637438496) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359079))) (node (node (node (lf 9463472261) (lf 123154362794024) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 136351656640566) (lf 125355869642884) (lf 125355869642884)) (node (lf 5704933443) (lf 7453232278088559411208) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 936853188446388286) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 1144030862041055243) (lf 1433745) (lf 1433745)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224275530) (lf 7453178237092054122508) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293449)) (node (node (lf 47832447000599) (lf 1143997876692123672) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911309487) (lf 1117015860944044104) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789603) (lf 6125039690877872898070) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 87971467526284) (lf 139646433034280) (lf 87971467526284) (lf 87971467526284)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 855771894694527008) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 1122313) (lf 14227767307) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 14362001480) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 186922681647124) (lf 936849886690279432) (lf 186922681647124) (lf 186922681647124)) (node (lf 3080313) (lf 999910180299456586) (lf 3080313) (lf 3080313))) (node (node (lf 9731940489) (lf 1144034160575987723) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 954865387798429750) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034767) (lf 999900281742016524) (lf 53332690034767) (lf 53332690034767)) (lf 3277077)) (node (node (lf 7896026205551422750854) (lf 1409180) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926021586976) (lf 8634040108973627719756) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892455) (lf 999900282413105174) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 10671579287) (lf 14631141466) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 8190984947447971807240) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485287) (lf 828753601907441700) (lf 140203773485287) (lf 140203773485287)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 10201653272) (lf 155659) (lf 155659)) (node (lf 8264866511433774596240) (lf 119858310889544) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7449731147) (lf 1044917586049024008) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 127555698212902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1206973497100812292) (lf 963870384875814966) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 128654538801314) (lf 123159530176596) (lf 128654538801314) (lf 128654538801314)) (node (lf 16577650887) (lf 7674755336560062316552) (lf 16577650887) (lf 16577650887)) (node (lf 140204310388927) (lf 130857453862980) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013707411) (lf 954848893110747160) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 112162668904520) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144037465621479582) (lf 747678906567671828) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3195173)) (node (node (lf 10268876937) (lf 136349911810120) (lf 10268876937) (lf 10268876937)) (node (lf 55531042021381) (lf 9371972926716181774420) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805189808295) (lf 936849887898239002) (lf 135805189808295) (lf 135805189808295)) (lf 3342687))) (node (node (node (lf 1597603) (lf 1277963) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 1144046258291196016) (lf 1466531) (lf 1466531)) (node (lf 132506252353741) (lf 1044923083607244808) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 999900284157935664) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 128651921014856) (lf 253969) (lf 253969)) (node (lf 1450159) (lf 125358956118106) (lf 1450159) (lf 1450159)) (node (lf 16711950549) (lf 7305577262904345001996) (lf 16711950549) (lf 16711950549)) (lf 3318163)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (node (lf 136351858475160) (lf 1144039662160953444) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101206689) (lf 7453376399873705295892) (lf 15101206689) (lf 15101206689)) (lf 3424567)) (node (node (lf 120409073868947) (lf 14362001448) (lf 120409073868947) (lf 120409073868947)) (node (lf 117661100425350) (lf 9150593986731289870426) (lf 117661100425350) (lf 117661100425350)) (node (lf 136355549880548) (lf 828759099197227040) (lf 136355549880548) (lf 136355549880548)) (lf 3359083))) (node (node (node (lf 11074117765) (lf 139647037456424) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 14228602964) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430150867) (lf 8781397851398063046664) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 108863999754308) (lf 16712130775) (lf 16712130775))) (node (node (lf 95668115996806) (lf 1035945571099918422) (lf 95668115996806) (lf 95668115996806)) (node (lf 132503030849709) (lf 139653278580836) (lf 132503030849709) (lf 132503030849709)) (node (lf 12765570287405265141786) (lf 7305631306099873546252) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 8855401009271242670104) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551833775) (lf 1080990361923141704) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442819) (lf 1044923084546768918) (lf 15772442819) (lf 15772442819)) (lf 3342663)) (node (node (lf 4228128799) (lf 1026938369496236072) (lf 4228128799) (lf 4228128799)) (node (lf 99740291233317385855918090) (lf 9372026978707803340900) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574823) (lf 936836688792551456) (lf 69826572574823) (lf 69826572574823)) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 15301927012) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 15435874376) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916693) (lf 855758700554993672) (lf 14295916693) (lf 14295916693)) (node (lf 16712130793) (lf 1071971072872398928) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805715081) (lf 1053965465221333003) (lf 10805715081) (lf 10805715081)) (node (lf 837769598262853778) (lf 1035930181091246134) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825498701911) (lf 1071933684510654476) (lf 69825498701911) (lf 69825498701911)) (lf 3277079)) (node (node (lf 18143619768329) (lf 1523868) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 8634085144969901506636) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 891795194289618966) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673)) (node (node (lf 14966579351) (lf 15704883306) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061920104516) (lf 5903624711100845686792) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080995317913796782) (lf 891813892295540772) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 918817895927611416) (lf 548883) (lf 548883)) (node (lf 1008894837687255184) (lf 1080976072298594380) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1712209) (lf 7453178234893030866952) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 936839987327434790) (lf 16174948529) (lf 16174948529))) (node (node (lf 1207006482449645572) (lf 1053942375476805643) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879686309) (lf 131955623329876) (lf 11879686309) (lf 11879686309)) (node (lf 118211661586583) (lf 8781587002582412951560) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089209) (lf 8781587036667273412678) (lf 2089209) (lf 2089209))) (node (node (lf 14161207443) (lf 94568200863768) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 1035940076964331596) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 792714902841458708) (lf 53332689952801) (lf 53332689952801)) (lf 3260711)) (node (node (lf 12416393353) (lf 1035951070067343456) (lf 12416393353) (lf 12416393353)) (node (lf 97926681115943860034904068) (lf 9150566962934502342742) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076843046387410583718) (lf 8191210137324945391642) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473761))) (node (node (node (lf 1409359877) (lf 128653330300939) (lf 1409359877) (lf 1409359877)) (node (lf 1315073083908046852) (lf 116560447045686) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131956429430988) (lf 7453223270889304653832) (lf 131956429430988) (lf 131956429430988)) (node (lf 8523817079) (lf 999895880608284720) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 981896874993221643) (lf 385035) (lf 385035)) (node (lf 1433767) (lf 136354072559706) (lf 1433767) (lf 1433767)) (node (lf 136354475983060) (lf 1044916486805815308) (lf 136354475983060) (lf 136354475983060)) (lf 3482023)) (node (node (lf 954848893111279762) (lf 126454038577176) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819325083) (lf 981896874993221704) (lf 12819325083) (lf 12819325083)) (node (lf 6913040483) (lf 8781541973183208931348) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 88521223397525) (lf 15435874344) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535120453701) (lf 9150621008329054142554) (lf 44535120453701) (lf 44535120453701)) (node (lf 199018987479114) (lf 855785095008075808) (lf 199018987479114) (lf 199018987479114)) (lf 3506539))) (node (node (node (lf 73735) (lf 11543830600) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 15302344804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698602707) (lf 7305703361494888349704) (lf 14698602707) (lf 14698602707)) (node (lf 17114783927) (lf 15570763844) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 1144031962157006934) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 139653412798566) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 120410684874907) (lf 7010555458514021908492) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 118208171548823) (lf 8855473066865280729112) (lf 118208171548823) (lf 118208171548823)) (node (lf 1144019321196298398) (lf 1144042956669141064) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 195719848542276) (lf 792716002353086486) (lf 195719848542276) (lf 195719848542276)) (lf 3162443)) (node (node (lf 6375596059) (lf 1035953265466703912) (lf 6375596059) (lf 6375596059)) (node (lf 129207314784459) (lf 5903588682303826657288) (lf 129207314784459) (lf 129207314784459)) (node (lf 110620845065368920025317422) (lf 7453376406470775062560) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 15704342535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732491784) (lf 17046683720) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 52232641372183) (lf 8191210127429340741640) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039993) (lf 891817184522174526) (lf 2039993) (lf 2039993))) (node (node (lf 14027071633) (lf 1144037459715145824) (lf 14027071633) (lf 14027071633)) (node (lf 65424633159703) (lf 1116992771199664182) (lf 65424633159703) (lf 65424633159703)) (node (lf 105784551419033653416149022) (lf 8191264172823892541452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490073)) (node (node (lf 84122774184073) (lf 14362574934) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 8855464088253328293964) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 7674737329858134196246) (lf 135805726957799) (lf 135805726957799)) (lf 3490133)) (node (node (lf 53328528793625) (lf 102266796605494) (lf 53328528793625) (lf 53328528793625)) (node (lf 114912724082829) (lf 666607516205088776) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 891802890871013412) (lf 1974385) (lf 1974385)) (lf 83571943604235)))) (node (node (node (node (lf 1204357) (lf 1008889888475185176) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 1008923975818674262) (lf 6644097059) (lf 6644097059)) (node (lf 62127843418185) (lf 6125039683181291503624) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 1044943976341749798) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 119859250413579) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634421388) (lf 123159664394326) (lf 96768634421388) (lf 96768634421388)) (node (lf 135804116066455) (lf 5682263784414951669772) (lf 135804116066455) (lf 135804116066455)) (node (lf 2040033) (lf 1044949476315889738) (lf 2040033) (lf 2040033))) (node (node (lf 1220629) (lf 1143997876691861528) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1144026468021420108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556703776) (lf 101165002424340) (lf 193520556703776) (lf 193520556703776)) (lf 3457321)) (node (node (lf 10404368998033136959498) (lf 1144039660147687524) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56630687899719) (lf 8486529212276024311894) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 828752502127362080) (lf 136904835916005) (lf 136904835916005)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 9060286504) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642914) (lf 125356540198966) (lf 125355869642914) (lf 125355869642914)) (node (lf 131956429430928) (lf 828753600028393480) (lf 131956429430928) (lf 131956429430928)) (node (lf 8523800679) (lf 1044949474571059248) (lf 8523800679) (lf 8523800679))) (node (node (lf 647215) (lf 1144026463994478603) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (node (lf 136354475966616) (lf 7453160222693544607756) (lf 136354475966616) (lf 136354475966616)) (lf 3178761)) (node (node (lf 1237015) (lf 139648178307096) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 1144031961552699464) (lf 4228309039) (lf 4228309039)) (node (lf 6913024035) (lf 6125012669280108625942) (lf 6913024035) (lf 6913024035)) (lf 3195205)) (node (node (lf 720662262378037388) (lf 17046683688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1477224663142154308) (lf 8486529217773582450784) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040943843) (lf 936849888300892192) (lf 16040943843) (lf 16040943843)) (lf 3342703))) (node (node (node (lf 1122439) (lf 1523723) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 16644522104) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569875) (lf 855785093397463048) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 999907981276201030) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 1026940568519524363) (lf 5435957257) (lf 5435957257)) (node (lf 3691405347) (lf 136355548954736) (lf 3691405347) (lf 3691405347)) (node (lf 120410617757850) (lf 101164465553420) (lf 120410617757850) (lf 120410617757850)) (lf 3326223)) (node (node (lf 6715326495144419672198) (lf 1277992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516145) (lf 8412670172889455689804) (lf 516145) (lf 516145)) (node (lf 15571132642) (lf 101165136642070) (lf 15571132642) (lf 15571132642)) (lf 3375437)) (node (node (lf 10805829787) (lf 1409096) (lf 10805829787) (lf 10805829787)) (node (lf 128657491853515) (lf 630578719186059272) (lf 128657491853515) (lf 128657491853515)) (node (lf 140203907735787) (lf 8781541979780278698016) (lf 140203907735787) (lf 140203907735787)) (lf 3473785))) (node (node (node (lf 684626317392527492) (lf 16107044875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550774947) (lf 123158993305676) (lf 12550774947) (lf 12550774947)) (node (lf 12618104422856248672278) (lf 999873890375729160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563640414) (lf 936857579513495620) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1543675923) (lf 1117019160485757030) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 9150539923744552026166) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025195735) (lf 828744804740546580) (lf 123710025195735) (lf 123710025195735)) (lf 3277083)) (node (node (lf 101715631349911) (lf 15436316774) (lf 101715631349911) (lf 101715631349911)) (node (lf 1017928978064261315) (lf 9372062994310682837068) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805324288167) (lf 8781587010278994346006) (lf 135805324288167) (lf 135805324288167)) (lf 3359067)) (node (node (lf 6509830161) (lf 112162669690956) (lf 6509830161) (lf 6509830161)) (node (lf 13758972044) (lf 1044916486537379848) (lf 13758972044) (lf 13758972044)) (node (lf 1657386792661942320) (lf 828759099599880230) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 112159246352395))))) (node (node (node (node (node (lf 155653) (lf 85772107710471) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 128655344107626) (lf 123705863938201) (lf 123705863938201)) (node (lf 7449747535) (lf 7305586267904576503816) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 909828290939273254) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 221195) (lf 100064618414134) (lf 221195) (lf 221195)) (node (lf 15772115119) (lf 139651667968076) (lf 15772115119) (lf 15772115119)) (node (lf 14967038151) (lf 8191246156226359771144) (lf 14967038151) (lf 14967038151)) (node (lf 17114718431) (lf 999913472794427460) (lf 17114718431) (lf 17114718431))) (node (node (lf 3422773267) (lf 1144046255204073483) (lf 3422773267) (lf 3422773267)) (node (lf 135802505339063) (lf 9371954895824997842998) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202699612319) (lf 7674566191972782178324) (lf 140202699612319) (lf 140202699612319)) (lf 3244321)) (node (node (lf 88520954912905) (lf 1008906382558887990) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530505183301) (lf 8634103163766457532500) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 828753601236353050) (lf 135805726941383) (lf 135805726941383)) (lf 3162463))) (node (node (node (lf 1597575) (lf 10469310471) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 1144039661221429348) (lf 1368227) (lf 1368227)) (node (lf 101553901283135817486237712) (lf 7305631303900850290696) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 891813893100847152) (lf 2023635) (lf 2023635))) (node (node (lf 774704907479523460) (lf 117653516124167) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228243495) (lf 136353804124246) (lf 4228243495) (lf 4228243495)) (node (lf 16711950551) (lf 828743704692031500) (lf 16711950551) (lf 16711950551)) (lf 3195139)) (node (node (lf 117108525670547) (lf 10201137176) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 1035951072080609376) (lf 16644513974) (lf 16644513974)) (node (lf 123710025113761) (lf 936830091722784788) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 120409073885339) (lf 1523752) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217821735768226848774) (lf 9372062999808240975958) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957033582820) (lf 7305658338692754096160) (lf 131957033582820) (lf 131957033582820)) (lf 3408231))) (node (node (node (lf 10000343173) (lf 125353386082344) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 139650191573046) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 7674593206973476683784) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 999903583229689918) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 1008923973335646294) (lf 1302663) (lf 1302663)) (node (lf 7583703087) (lf 128658162139236) (lf 7583703087) (lf 7583703087)) (node (lf 1558297154224275482) (lf 8191048000041778364428) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326217)) (node (node (lf 84022336846697872777953286) (lf 8265060162915189489688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911309471) (lf 1080989262411497544) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772475619) (lf 6493974572352735019030) (lf 15772475619) (lf 15772475619)) (lf 3227975)) (node (node (lf 1302559) (lf 1008918473160097832) (lf 1302559) (lf 1302559)) (node (lf 58829979623499) (lf 9372063005305799114848) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 7305766425083811184672) (lf 62129856929895) (lf 62129856929895)) (lf 3482023))) (node (node (node (lf 22541666164741) (lf 14362402902) (lf 22541666164741) (lf 22541666164741)) (node (lf 8486322024707295297670) (lf 14630469704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531270608053633044) (lf 999900281473581064) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130793) (lf 127556906319946) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805715085) (lf 1026943869403299936) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 981886985562701878) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 127555697999884) (lf 69825498701915) (lf 69825498701915)) (lf 3162391)) (node (node (lf 1253401) (lf 11544002632) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 8855401037858544992332) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 127555698081814) (lf 56631493189671) (lf 56631493189671)) (lf 3211601)) (node (node (lf 12819095707) (lf 15033794656) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 1044912088490803208) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 1044926384021225508) (lf 131407411994799) (lf 131407411994799)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 819738704125280280) (lf 286731) (lf 286731)) (node (lf 1008894837821505688) (lf 123156845822024) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6375989319) (lf 828747002958528520) (lf 6375989319) (lf 6375989319)) (node (lf 16175145169) (lf 1071957877524906022) (lf 16175145169) (lf 16175145169))) (node (node (lf 9887797105876965343236) (lf 1008906381149601846) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 128655344124076) (lf 125358553464916) (lf 128655344124076) (lf 128655344124076)) (node (lf 14430036119) (lf 1044946173351772168) (lf 14430036119) (lf 14430036119)) (node (lf 140204310257855) (lf 1044946177512521798) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161191059) (lf 1035913686403563544) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 131953878499400) (lf 105015642841239) (lf 105015642841239)) (node (lf 1144037465621446814) (lf 7305658332095684329492) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162407)) (node (node (lf 12416393365) (lf 1008918477186793548) (lf 12416393365) (lf 12416393365)) (node (lf 97926090784102505085681668) (lf 9372062998708729348180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 999900282681540634) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375457))) (node (node (node (lf 873787397950718084) (lf 116558702633044) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1859747) (lf 12483739702) (lf 1859747) (lf 1859747)) (node (lf 123709085556881) (lf 6493992579054663139336) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 127555698294832) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 136348502523976) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (node (lf 15101239449) (lf 7453151215494289850380) (lf 15101239449) (lf 15101239449)) (lf 3326211)) (node (node (lf 117108525670533) (lf 119856968712216) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513944) (lf 1117019163908309094) (lf 16644513944) (lf 16644513944)) (node (lf 1843361) (lf 7674737328758622568468) (lf 1843361) (lf 1843361)) (lf 3522871)) (node (node (lf 837756402579759250) (lf 14630469672) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 126457193447558) (lf 9371954915616207143002) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 7010555469509138186272) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 11074183301) (lf 1409031) (lf 11074183301) (lf 11074183301)) (node (lf 30239724199971) (lf 14362820694) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698586323) (lf 828759097586614280) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 111063023042628) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1053959967663112203) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 128658296356966) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 8781370831999322030092) (lf 122610245066955) (lf 122610245066955)) (lf 3260685)) (node (node (lf 100615582834835) (lf 9150566928849641881624) (lf 100615582834835) (lf 100615582834835)) (node (lf 140200551833759) (lf 1144040757645852744) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442787) (lf 828753600967917590) (lf 15772442787) (lf 15772442787)) (lf 3408201)) (node (node (lf 6375612447) (lf 1117012562409111592) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385788735498) (lf 9372026979807314968678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897071) (lf 999887084515262496) (lf 62129856897071) (lf 62129856897071)) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 15301640203) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 15704342600) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295908500) (lf 7305766411889671651336) (lf 14295908500) (lf 14295908500)) (node (lf 16712130745) (lf 127558248497246) (lf 16712130745) (lf 16712130745))) (node (node (lf 11879456905) (lf 1080987064931844192) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 1116994974384062518) (lf 1499191) (lf 1499191)) (node (lf 53332690001951) (lf 7674737324360576057356) (lf 53332690001951) (lf 53332690001951)) (lf 3293463)) (node (node (lf 18143619751945) (lf 1278024) (lf 18143619751945) (lf 18143619751945)) (node (lf 5570617411) (lf 8855446073854818779212) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777123) (lf 936831191234412566) (lf 131407277777123) (lf 131407277777123)) (lf 3391829)) (node (node (lf 14966841503) (lf 16107536496) (lf 14966841503) (lf 14966841503)) (node (lf 1495239061920104460) (lf 6124985639985762959368) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1144046262788374702) (lf 936849888569327652) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 954846692946640920) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1117004869317623884) (lf 1335331) (lf 1335331)) (node (lf 53331750412361) (lf 7674539163777948139528) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367650955440) (lf 999890383050145830) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 86321394720901) (lf 1080963973643681803) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686285) (lf 136353669906516) (lf 11879686285) (lf 11879686285)) (node (lf 135804653068487) (lf 1044957168468213768) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089201) (lf 1044957172628963398) (lf 2089201) (lf 2089201))) (node (node (lf 12013756563) (lf 10200875032) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1053954475473846348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818512) (lf 7305703368091958116372) (lf 193520556818512) (lf 193520556818512)) (lf 3309863)) (node (node (lf 6789122479188201341064) (lf 1080987066341130336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630279) (lf 8412724221582542372950) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 127553684144154) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 136349911933048) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 117659958689846) (lf 125905692565667) (lf 125905692565667)) (node (lf 123159329734800) (lf 7674584199774221926408) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121147495) (lf 127555160539184) (lf 8121147495) (lf 8121147495))) (node (node (lf 647179) (lf 1008918475777507404) (lf 647179) (lf 647179)) (node (lf 1564847) (lf 139652607492186) (lf 1564847) (lf 1564847)) (node (lf 123159665344664) (lf 8781316788803793485836) (lf 123159665344664) (lf 123159665344664)) (lf 3514795)) (node (node (lf 954846693886673028) (lf 128653061865496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550824091) (lf 1026932871938015304) (lf 12550824091) (lf 12550824091)) (node (lf 7181475939) (lf 7674755343157132083220) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 88521223397517) (lf 15704342568) (lf 88521223397517) (lf 88521223397517)) (node (lf 40136939708425) (lf 9371981937213971415130) (lf 40136939708425) (lf 40136939708425)) (node (lf 199018786078794) (lf 101165807730720) (lf 199018786078794) (lf 199018786078794)) (lf 3162479))) (node (node (node (lf 188423) (lf 117659288002646) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 15436562534) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430134467) (lf 7453277314084833198088) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 130854232637508) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 1144031961552699403) (lf 5435957261) (lf 5435957261)) (node (lf 131953275027600) (lf 131957099724906) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060489244874) (lf 792710504794947596) (lf 122060489244874) (lf 122060489244874)) (lf 3244303)) (node (node (lf 118209782161559) (lf 9150638986443679940632) (lf 118209782161559) (lf 118209782161559)) (node (lf 1144019321196232862) (lf 1117024657037197384) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 195719848542244) (lf 7305703369191469744150) (lf 195719848542244) (lf 195719848542244)) (lf 3195211)) (node (node (lf 4228112407) (lf 1144042956669141032) (lf 4228112407) (lf 4228112407)) (node (lf 129207314768067) (lf 6124949611188743929864) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332299202606) (lf 7674737335355692335136) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3408249))) (node (node (node (lf 79791760605869319544422404) (lf 15704580202) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745468579) (lf 116561923440716) (lf 11745468579) (lf 11745468579)) (node (lf 65427317907479) (lf 891787497708224520) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712016057) (lf 936853181466968126) (lf 16712016057) (lf 16712016057))) (node (node (lf 14027202705) (lf 1144037459110920203) (lf 14027202705) (lf 14027202705)) (node (lf 11437260579116744491030) (lf 1144014369366540342) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105785658228184424664121374) (lf 8781559983183671934988) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162395)) (node (node (lf 101715094462613) (lf 14631010394) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 9150611993433217990732) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 8191246163922941165590) (lf 131407277777095) (lf 131407277777095)) (lf 3359063)) (node (node (lf 2214797329) (lf 100067101442102) (lf 2214797329) (lf 2214797329)) (node (lf 13960323274) (lf 7305577260705321746440) (lf 13960323274) (lf 13960323274)) (node (lf 62129856716849) (lf 7674737337554715590692) (lf 62129856716849) (lf 62129856716849)) (lf 10470088715)))) (node (node (node (node (lf 1335429) (lf 1035911486239457304) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1026943871886327904) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192781) (lf 6493974564656153624584) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 1044949473899970598) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 125356808634379) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 125358687682646) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 5903624713299868942348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1974497) (lf 1044957173300052048) (lf 1974497) (lf 1974497))) (node (node (lf 1243006692703223812) (lf 11543969816) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 1117009268303659092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321425) (lf 891813891221798932) (lf 15101321425) (lf 15101321425)) (lf 3522857)) (node (node (lf 102815008792731) (lf 1409064) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630687883331) (lf 8634103164865969160278) (lf 56630687883331) (lf 56630687883331)) (node (lf 136905372803303) (lf 7305649331493499338784) (lf 136905372803303) (lf 136905372803303)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 4832165899) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 126456051843126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 7010510420318724866056) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 104465953226814) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723245044590002182) (lf 963886874261880843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 8781325796003048243212) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 30238247673875) (lf 918817891968155672) (lf 30238247673875) (lf 30238247673875)) (node (lf 8523341879) (lf 1080983764853276744) (lf 8523341879) (lf 8523341879)) (node (lf 15504023779) (lf 828747003898052630) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 87971467575444) (lf 102266795638824) (lf 87971467575444) (lf 87971467575444)) (node (lf 1477220814650114056) (lf 9371972933313251541088) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040943819) (lf 999900283084193824) (lf 16040943819) (lf 16040943819)) (lf 3375473))) (node (node (node (lf 1237127) (lf 1105992) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 17047175294) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043744303020015894674) (lf 101164197117960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 25233924214) (lf 127556637884486) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288604689) (lf 1053962166686400523) (lf 3288604689) (lf 3288604689)) (node (lf 3691405331) (lf 139654083887216) (lf 3691405331) (lf 3691405331)) (node (lf 999919527894007962) (lf 891813890684928012) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178773)) (node (node (lf 7895918115861830975622) (lf 112160655638568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516129) (lf 8855392030659290234956) (lf 516129) (lf 516129)) (node (lf 127558718603428) (lf 891813891356016662) (lf 127558718603428) (lf 127558718603428)) (lf 3391821)) (node (node (lf 10805829783) (lf 13691617356) (lf 10805829783) (lf 10805829783)) (node (lf 1053962173263995074) (lf 7305541231908302716936) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 132507192090799) (lf 8191291205416773091360) (lf 132507192090799) (lf 132507192090799)) (lf 3506553))) (node (node (node (lf 79174032212100) (lf 16644104312) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772000419) (lf 125358016593996) (lf 15772000419) (lf 15772000419)) (node (lf 12618104419007622332438) (lf 127552476184584) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884563640382) (lf 999907975236206660) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812111379) (lf 1144040758250029158) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 9371900852629469298742) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202833862875) (lf 7305586274501646270484) (lf 140202833862875) (lf 140202833862875)) (lf 3293467)) (node (node (lf 10805780631) (lf 15704752234) (lf 10805780631) (lf 10805780631)) (node (lf 46734143692867) (lf 8412679184486756958292) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608413863) (lf 6125039693076896153626) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)) (node (node (lf 10625756950164884619280) (lf 117660227829846) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13960323212) (lf 8781316786604770230280) (lf 13960323212) (lf 13960323212)) (node (lf 1657386792661942320) (lf 1044931881713664038) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 117656804573195))))) (node (node (node (node (node (lf 286725) (lf 85772108619800) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 131953878990960) (lf 123705863938193) (lf 123705863938193)) (node (lf 5302214727) (lf 7674521149379438624776) (lf 5302214727) (lf 5302214727)) (node (lf 16175194321) (lf 936849888703545382) (lf 16175194321) (lf 16175194321))) (node (node (lf 614411) (lf 918834384642424843) (lf 614411) (lf 614411)) (node (lf 15772115107) (lf 117661971955796) (lf 15772115107) (lf 15772115107)) (node (lf 16577716439) (lf 1044943974328483848) (lf 16577716439) (lf 16577716439)) (node (lf 17114587327) (lf 127557308121156) (lf 17114587327) (lf 17114587327))) (node (node (lf 10134659219) (lf 85772107841560) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 9371981917422762115126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465621479638) (lf 8781370836397368541204) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277089)) (node (node (lf 101715631349909) (lf 1116992773615976502) (lf 101715631349909) (lf 101715631349909)) (node (lf 55531042054213) (lf 8855464092651374805076) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 828759098794573850) (lf 135805726941351) (lf 135805726941351)) (lf 3277151))) (node (node (node (lf 1335443) (lf 1277959) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 1117019162968784998) (lf 12013854883) (lf 12013854883)) (node (lf 101553901350691461298487312) (lf 7453205256490795139080) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 909828291610361904) (lf 2023603) (lf 2023603))) (node (node (lf 918820095555379332) (lf 123154362794056) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449468967) (lf 139652339056726) (lf 7449468967) (lf 7449468967)) (node (lf 15101255833) (lf 7010429357724455305228) (lf 15101255833) (lf 15101255833)) (lf 3227907)) (node (node (lf 86321931657349) (lf 112160387203096) (lf 86321931657349) (lf 86321931657349)) (node (lf 136351858475160) (lf 1053965470590124128) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321377) (lf 127553281490964) (lf 15101321377) (lf 15101321377)) (lf 3309875)) (node (node (lf 102815008776339) (lf 589864) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217821735768159698950) (lf 8412724223781565628506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 7674593220167616217120) (lf 136355080093924) (lf 136355080093924)) (lf 3424615))) (node (node (node (lf 11074084997) (lf 126452897726504) (lf 11074084997) (lf 11074084997)) (node (lf 56627600613411) (lf 1523784) (lf 56627600613411) (lf 56627600613411)) (node (lf 6107619411) (lf 8191102041038283653128) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 127556101013566) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433735) (lf 1008923970718318603) (lf 1433735) (lf 1433735)) (node (lf 7583703081) (lf 131956697071716) (lf 7583703081) (lf 7583703081)) (node (lf 1558297154224209946) (lf 8781343810401557757964) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178765)) (node (node (lf 84023517438318590189256710) (lf 8855355973274968883224) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551866551) (lf 1117018059967332424) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007363) (lf 828750302432985110) (lf 15504007363) (lf 15504007363)) (lf 3260743)) (node (node (lf 2214846491) (lf 1080976068271767592) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 9371981942711529554020) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 7674701306558673305632) (lf 69826572574827) (lf 69826572574827)) (lf 3506545))) (node (node (node (lf 22541666230281) (lf 14630469643) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663461) (lf 15033172040) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531270608053633044) (lf 127555697967112) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040055) (lf 999913478834339920) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 1026943867054456843) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1008908583326974006) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034719) (lf 7453340366678639755276) (lf 53332690034719) (lf 53332690034719)) (lf 3211543)) (node (node (lf 18143619768341) (lf 131952939335792) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 8855419052257054507084) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1071957876451164182) (lf 61029808136231) (lf 61029808136231)) (lf 3244369)) (node (node (lf 14966579355) (lf 15302230116) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 8781280757807751200776) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485231) (lf 828759099465662500) (lf 140203773485231) (lf 140203773485231)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 83571943997464) (lf 548875) (lf 548875)) (node (lf 1008894837821505680) (lf 139649520484424) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449731143) (lf 693629113969360904) (lf 7449731143) (lf 7449731143)) (node (lf 16175145137) (lf 855775193229410342) (lf 16175145137) (lf 16175145137))) (node (node (lf 9887797105876965343236) (lf 1008906378532012043) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 128655344107682) (lf 126458065109076) (lf 128655344107682) (lf 128655344107682)) (node (lf 16577650839) (lf 8191291192222633558024) (lf 16577650839) (lf 16577650839)) (node (lf 140203773386943) (lf 8191291226307494019142) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403111059) (lf 1116978479696379928) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 136351925076040) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144036915530088606) (lf 8781397857995132813332) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3211559)) (node (node (lf 10805780617) (lf 1053954473460580428) (lf 10805780617) (lf 10805780617)) (node (lf 97926681079912863791333380) (lf 8412697199984778100822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 127555698114586) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225))) (node (node (node (lf 1089541) (lf 117658214260822) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 12214403126) (lf 1351717) (lf 1351717)) (node (lf 132505178579089) (lf 828752500516749320) (lf 132505178579089) (lf 132505178579089)) (node (lf 135255098540210) (lf 891809487940780080) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 647185) (lf 139647037456456) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (node (lf 16711852185) (lf 7674512144379207122956) (lf 16711852185) (lf 16711852185)) (lf 3350935)) (node (node (lf 702645114753925252) (lf 123155503644696) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819325107) (lf 1144040761672581222) (lf 12819325107) (lf 12819325107)) (node (lf 15101206689) (lf 8191246162823429537812) (lf 15101206689) (lf 15101206689)) (lf 3162431)) (node (node (lf 981871590655615122) (lf 15033172008) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 126458200121478) (lf 8855464095949909688410) (lf 126458200121478) (lf 126458200121478)) (node (lf 1630363545429098570) (lf 792721499911225376) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441003))) (node (node (node (lf 738671712145571973) (lf 1409159) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 56628540203047) (lf 14631256154) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916739) (lf 7010555456314998652936) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 114361557975108) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 1080981567373705302) (lf 1140957193) (lf 1140957193)) (node (lf 97318457409680) (lf 131956831289446) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066907) (lf 828753600296828940) (lf 122610245066907) (lf 122610245066907)) (lf 3326221)) (node (node (lf 118207768879251) (lf 8855446045267516456984) (lf 118207768879251) (lf 118207768879251)) (node (lf 860289795624386718) (lf 1080992560946430024) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8634112179769926238370) (lf 828759098526138390) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457353)) (node (node (lf 2080595991) (lf 1026943867054456872) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 9372063010803357253738) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 127554086797344) (lf 69826438324327) (lf 69826438324327)) (lf 3424627))) (node (node (node (lf 79790579942186610048679940) (lf 15436144742) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732508196) (lf 16107044936) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1761367) (lf 7453340364479616499720) (lf 1761367) (lf 1761367)) (node (lf 2040041) (lf 1071978769453793374) (lf 2040041) (lf 2040041))) (node (node (lf 14026940553) (lf 1080987063388209163) (lf 14026940553) (lf 14026940553)) (node (lf 30239992635415) (lf 1053942375476953142) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701855) (lf 1044943974596919308) (lf 69825498701855) (lf 69825498701855)) (lf 3326231)) (node (node (lf 1261025489527668744) (lf 13691486284) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 6644359235) (lf 9150593979034708475980) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 127553415708694) (lf 128108608643271) (lf 128108608643271)) (lf 3424597)) (node (node (lf 8191210140627843104918) (lf 16644407416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495237412451287052) (lf 6493920521460625080328) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144046262788341934) (lf 999900283352629284) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963853892201398296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1080980470345105492) (lf 2617548835) (lf 2617548835)) (node (lf 62128917192783) (lf 1044919785072312328) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 127554489450534) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 1144014369970962486) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 139652204838996) (lf 11611185293) (lf 11611185293)) (node (lf 122609976533143) (lf 1071984263790706696) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089185) (lf 8781650087062056714310) (lf 2089185) (lf 2089185))) (node (node (lf 14161240211) (lf 83567715876888) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1080976073238118476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818464) (lf 7674638249566820237332) (lf 193520556818464) (lf 193520556818464)) (lf 3326247)) (node (node (lf 1269787) (lf 1117015863360159840) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 8486511197877514797142) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 7674737332057157451802) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 327691) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 119858981978166) (lf 125905692565637) (lf 125905692565637)) (node (lf 131955422757008) (lf 1044925282630533128) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147479) (lf 7674737344151785357360) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 1053954470104891403) (lf 385055) (lf 385055)) (node (lf 1958063) (lf 125359358771296) (lf 1958063) (lf 1958063)) (node (lf 136353804877976) (lf 5682272791614206427148) (lf 136353804877976) (lf 136353804877976)) (lf 3547567)) (node (node (lf 954848892909928580) (lf 131951596797976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155454618) (lf 1117004865827602504) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 8191291198819703324692) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 86322065875085) (lf 16107044904) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453641) (lf 8855491117547673960538) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098570) (lf 891813892027105312) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3285391))) (node (node (node (lf 319495) (lf 128654404042763) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 15704997994) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134419) (lf 7674638242969750470664) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 909835988728627270) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 1008926172358901850) (lf 2214731785) (lf 2214731785)) (node (lf 131953275011216) (lf 136355146301546) (lf 131953275011216) (lf 131953275011216)) (node (lf 122060489244826) (lf 7305703363693911605260) (lf 122060489244826) (lf 122060489244826)) (lf 3260687)) (node (node (lf 118209782145171) (lf 9372026936926361485336) (lf 118209782145171) (lf 118209782145171)) (node (lf 1144019320927797406) (lf 1144046255204073544) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 195719848296484) (lf 7674638250666331865110) (lf 195719848296484) (lf 195719848296484)) (lf 3244363)) (node (node (lf 6375596055) (lf 12215222326) (lf 6375596055) (lf 6375596055)) (node (lf 119860459299010) (lf 6493884492663606050824) (lf 119860459299010) (lf 119860459299010)) (node (lf 110621361574202983892762670) (lf 8191246169420499304480) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3424633))) (node (node (node (lf 79791760605869320014209030) (lf 15704342539) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12550791341) (lf 117661435084876) (lf 12550791341) (lf 12550791341)) (node (lf 65426780905495) (lf 909801896486141960) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 7674737351848366751806) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252833928) (lf 1053967664244621323) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578646) (lf 8855355989767643299894) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658228184424395685918) (lf 8781587004781436207116) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195163)) (node (node (lf 10268893333) (lf 15033663584) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 9371972922318135263308) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1044943975268007958) (lf 131407277777063) (lf 131407277777063)) (lf 3424599)) (node (node (lf 53328528744465) (lf 1008906383632629814) (lf 53328528744465) (lf 53328528744465)) (node (lf 114362968260748) (lf 7674512142180183867400) (lf 114362968260748) (lf 114362968260748)) (node (lf 202317723713616) (lf 1044949473765752868) (lf 202317723713616) (lf 202317723713616)) (lf 9060024331)))) (node (node (node (node (lf 1597573) (lf 1080947482513244184) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 1035951071141085280) (lf 1351843) (lf 1351843)) (node (lf 62128917192777) (lf 828750301493461000) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 1044957170481479718) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 128655343566859) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 126458199326806) (lf 3288719399) (lf 3288719399)) (node (lf 15101255893) (lf 6051198665889813790732) (lf 15101255893) (lf 15101255893)) (node (lf 139654621692128) (lf 8781650092559614853200) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 10182981044251920580612) (lf 1080958478770372632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 1144030866067931220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 936849887495585812) (lf 1843423) (lf 1843423)) (lf 3178801)) (node (node (lf 120407194837147) (lf 123156845821992) (lf 120407194837147) (lf 120407194837147)) (node (lf 98530627489893313900199942) (lf 9371972927815693402198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 1044925284241145888) (lf 136905372803301) (lf 136905372803301)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 116557292929064) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 128655075131446) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839167571) (lf 747672309497905160) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 891817192172601406) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 7010456379322219577356) (lf 52232909905995) (lf 52232909905995)) (lf 3227913)) (node (node (lf 30238650343447) (lf 1008889885857742872) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 1117012562409111624) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 7010456384819777716246) (lf 15772459235) (lf 15772459235)) (lf 3342661)) (node (node (lf 87971467575436) (lf 139650460008488) (lf 87971467575436) (lf 87971467575436)) (node (lf 1477224663142154248) (lf 9371981940512506298464) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15772442827) (lf 127555698163744) (lf 15772442827) (lf 15772442827)) (lf 3408241))) (node (node (node (lf 1368199) (lf 13690830855) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 13690830920) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 891813890416492552) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 1071965575314260038) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436088337) (lf 1080983766396960858) (lf 5436088337) (lf 5436088337)) (node (lf 1378131176212152338) (lf 139654620758136) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1826911) (lf 909828289194442764) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 7896026202252887867526) (lf 123155772080168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228259873) (lf 9150539935839179931724) (lf 4228259873) (lf 4228259873)) (node (lf 15369781412) (lf 909828289865531414) (lf 15369781412) (lf 15369781412)) (lf 3457357)) (node (node (lf 12819112095) (lf 14228488276) (lf 12819112095) (lf 12819112095)) (node (lf 128657491845314) (lf 7453115184498247565320) (lf 128657491845314) (lf 128657491845314)) (node (lf 140203907735783) (lf 1044949473497317408) (lf 140203907735783) (lf 140203907735783)) (lf 3539321))) (node (node (node (lf 83572078723204) (lf 16643981323) (lf 83572078723204) (lf 83572078723204)) (node (lf 15772115117) (lf 128656551526476) (lf 15772115117) (lf 15772115117)) (node (lf 14967038163) (lf 1071931485487398920) (lf 14967038163) (lf 14967038163)) (node (lf 1720444884563509310) (lf 127556636950596) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812127763) (lf 1080992560946429963) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9371909859828724056118) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025195679) (lf 828750302298767380) (lf 123710025195679) (lf 123710025195679)) (lf 3326235)) (node (node (lf 101715094462601) (lf 16107405424) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530236715075) (lf 9150566961834990714964) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526599) (lf 720660607338283034) (lf 131407143526599) (lf 131407143526599)) (lf 3440987)) (node (node (lf 88521357631641) (lf 119859251085402) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436465227) (lf 6124994647185017716744) (lf 5436465227) (lf 5436465227)) (node (lf 202317723467824) (lf 855785095410728998) (lf 202317723467824) (lf 202317723467824)) (lf 123154362793995))))))
set_option maxRecDepth 524288 in
private def p36954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc7bb4eab80be3aaa807c2bd01953e4e02e80431f25403602e81dd02f6056a805c54106f53d4e0ee805d02e23d4a804c08501fa0662803c54b00593e0e06c8f829ed3010c071805b1ed140162928ee0a007180c800c52b08750ec603083b08e633dcc3984fff8a1614347fec45309b5357e70282f11abd1d6639987589deb011c77a4079808a01e237ac7e10de93fee07d816702893fe60f381789fa7077406546e9829a046236bc2b70be101ee02d807a817b1b5c05e407b894e01ea0bcc0f5019505ce0bc805d02ba006c7c9407982e601e2371c7b70dc51b5602980bd00a61b543e886e91fa605127fbc5f508493fd63a086ba9fe7014c04386ab1fb53fc637b87429fdf017c2be83ae9edf3dbc05e4fed81ea3fa27f5c7430eab1f8c3aa4fe98556032a368c053017a1b443f086bb00e6001c1464fe7859a032a7b8c0bd1ee2051a589c5cf16253f9602f82ad01953f8e1dc84229fbf07440428fde9fc30bc438a4fdf81fe0bc47c4408f8062023a7edc3ff00a60dac7ed4fdd80a63f6e1db83a09faf3f5c05e4fd98ec610927ebc6d50d7e01ca36dc6db01793f56029816b028d3f4e176825c9da3144c7684fd18d7e1d9a7e7c6d101790a3614682528f9b1f943e686209f9b184416a4fcb80a609a401a806e8e471afc3914fc982d6035c135829f0e293de628984289ea3030406486790baa17cc16a471580a63de43c4871504a200440038f509ef3014c36186ed1ef13dbe7b782549f8f18441694fc59ee61be27acc017017a3d643524fc380ba07ac244815c8e7b1f4439e4fc1843e08fa7dfc6051dad1d2e399874a8e1b1c3405e4fbd80960a5c7ddc21f04711b4e36980bc9eb702f47ad81989da302f42148ed10da11b7e019805301ae01c436f811c9ecf08747b34fb9809a3e427dbc18706593ed602980cf011601c47d9c6bf0d953ec622384e109893ebe2708bbc9f5b11042304fab84de1c6c3ed4fa98cea0cb27d3c76b0e661b3a7d2c0e705320b3a7d1c63309ca1cb27c0c0e705323e027d0c2ad04b91c6e3e2871a9f3f19d41944f3f88823cfa35ac6b50ee53e763f5877d8fca1df27cdc5171dfe19823ebc7d90fad1b6636c80bc9f331de43cb87f08edb1f943b64f978c7a13ac33f4f9583ca0d623f3c7e90fce3cd236fc6df0fc61af27c9c0eb02f201e27c8c21d04713e3e02e81e90606056a7c6c04700fd1c463e887109f171c1435fc7d10d7d3e0e02b826b1f053e2602a80bd1ee2052a7c3c1df1f0b03cc2958210830b01140c24f83806601ba364c7e30d911c7e38f82c89f03012c0524f6f9ede1c427bfc1c71ed702f4046870d8da21f8436346af808601140e046ab8e9602f435786da8d471c3438a86a30d561aec3a48f6a9efb1b5405e4f6b9ed601ca3a2c7d10e893dee1b58473074d3de6037800502893dde0238ed88e431b243f187209eeb3dc405e4f6d9eda02f27b9c7d10dd13dc63748f6f8fa21b527b6c6d71dd60512392c6ab0e493dae00483a08dcb1f843724f6982ca01e27a2c06f017a3d1435d4f678572017c180825c8df71edc37d4f4d9e9a1c327b2c1cf02893d8e15c831a9ec31f843864f5f80b601e237bc7e30ded3d7610f82908e831f843a04f5b8dee3d663f186d29eaf1c040fe4f5581820b3a7a9c10702b51bae37587b70e253d460a2806f1e9f1b947a6c7e10d753d2e3f186de9e931aac38a4f478fd61eb63f287ac851b1c5405e86ab0db1090e15a828c847708ec00e82428e3f02f438f8f458fc21b423e1c05f0572087412f46b38d661f0a358c6b10fae198a7a1c01f005608e275cc41307e90d4e3198eb886a30d4c06483508e5b107c78146b78d6e1cb27a0c227045218ba79fc4631e7b1dcc33086b58d6a1f7235cc6b90fcd3cee0aa831a9e7302641fe4f378c6a197279ac6330cfd1ae635c87d30cc13cce20f85149e6319041cd84789e5f07b42864f2d8c661982795c22300593ca63b784629e4f18fc33f47298fd21ca2792c5150eda1f943c74f2383e204a40de4f21888e131278fc44108c53a4e2e5839b1d253c760a182f68f9f1f3c310476f8fb21dba379c6b50de51dee3f4877a9e371dec3f487d29e3303c4167472b8d621cac17b47758fd21dd278bc33705ce0a2a78ac099040e06fa789c22d056e0a2a788c6451e1f050c23d4f0d856a0a22785c2b305153c261e983f49e0f19ec2fb8f058fce1fa43de4f038cba3c0628a8eff8fae1f643c84efd887e118277dc337043e3be615a828a9def125c24881189deb016c076807880ff016c03f4ef386e20f5a778c37107bd3bbe0978027047d1cbe3f0872e875701841d686550755061602d80eb030a01ea776c7471dd71edc3754ee9875a3b9e2b785790c5d088e11082230c5d3b9603083aa9dc719d40c884ba9dc307842844edf81d6016c0c7807a8f0b062425d42138fc21e12106c2130182083276ec52508753b6e02d80ed00f93b6602d807c9daf03c416a4ed588463b4e3a08ed18fc21d8a767c43b1d9b03042854ecb83c20822764c05b01de01f2763c2b705193b1611282889d87197c2aa8ec18faa1e6e3f2879a9d7f0f142644ebd821a045c0de4ebb8c66165c2e18eb98cbe19f475bc7d31d6b1fa43f34eb38c6e1982758c117035d3abe31c86609d5b113c228802c9d57089415982649d531384753c44709853a9620d841f16dd) (ReplayFast.packedGroup 6 0x84289ac6fb0d9a0232899c1cf01fe0662898c187038144be15a80caa25b0ae412e512b81f603fc64d5129822a06c27b8c0551ee1449e2a391258cae18ba891c0c30d1e17b2390c7210591448612f801d1db1447e0f1810f02c5447624283ae9eeb07247ba8148a237079419982b5069d44661998f0c85af1e0c3f887810f52171c2d786170cf50b4616b80c305a1445e05181c2a22b3ad433d51138a661552888c43f08c51e263c48798a21310fc884510f8f361552886c4eb1f2e145c885c7950fe144267cb84630ede1fb2883c6331e7d441622984d6827304240d641338272006c09951038b8e19f2880c2b506ad43fe0748438a1fb0dc41d650fb8f3a1eba86ad0d507dd43e62728516a1ef1db43cd85530c3a118287ac4f1099543ce226846ca17f028c85f50f1814643be0d281c0a1db0554875c659093943a632c8318a1cf435486d50e589d6145a871c7a90b694386314855aa1bf137c79a50dd8cb2055418c50db8b8e16ca86cc53f0b81435e1e984d4a1ab1e2c3ad50d38eda13ac868c78f0a29433e0d284d6a19b139426350cb8fba1982794cf290efd432615a8354a18f1f5433050c5825a11b2861c5430a8200b2860c463023642fe0e183fd03e2104c28d50bd889a135285dc0870b653f9e1658fe68403081c10080caa173111c26550b7831a06f285ac53f0ab942ce3af8780a163087c14550af810e020c1f650ad810e4282855c65d21531f5c3d743ed883a0fb2853cfb1214b1dfc851c7d70cc1428629a85b4a13f11042644f95856a0ccc7ca509d8ca21a4284dc0570e921d147a490999efa00341295097810e102c3cb4d9381ca032a6b4c01b047135061fe83da9a7f34fc0e78d689a7f350469f81d71b2535060ea81d103b235026b4c1d303a235a284ac6c90e85424e1d08ff500e5334e15182a919a542460f0908f81e6032a846c03900aa034404587bb21171b9436350898a8a1702843c03d1ddd421601b83b50742420e7fa8070a1030abc7e6507f8086029a83ec45309a941ee0f1810f0359408e061902320f315142f650438116410c0fe50778906135283ac62f044600b42a08240a0e707541788144a0e312240b1503781aa00f481b506b837241aa803c54d200d15fe2bf85850c5d41be1ba83730c5d41b63a5839e9e9b3d341294d5f9abe3902835c52f041941a6297861305ae028c21c4f19855e3c62833c441098541960c18fc29eab03247aa4fcd81ea3f32831c60f05a941862018796a0bf01740f480ca859f0abc167505d80620ee41f4807120b73ecc04650598c260b527abc6e51ead415e29f855aa0ab0ac41674fd380ba3f4a829c4bd033541460e88198a09f07b4807504d86ce0e7a825c1e900ba403a824c15d208f00a4772504583fa0234821c6c90e05410608e903f8dc21b2a81ec5450b2540ee7e884229f173e2c0fe50398d1e408a81bc3e9011940d60c6832ca067088c11f50318c1a0394800502f89b6143a816c6bb1f0540ae2428ee4a0531e5c36d86bb0e9601cc004839ea04f11cc0a550258f2e3d5a7ecc7971fb1408e15e85eea043051c7e2cfc50335407e2378508a03b12240b0501b8dc61aa280cc6bf00e5405e1b383a09ff7041c0ad4ff38d1e0af41ab4fe3831a3ea27efc1d30f2d3f760378f4f1ec93f5633883249f9f01147af4fc98f2a14527dac0f308693dfe18e815c9ef711041c184609ef312341d74f6f82d63d927b5c6750b510c7632c8316862b0c54313831c8dab017c36a4f5188223d42777c0831ed50a3602b828c9dd3015c7b747e981a23dfa3f2c0611dd11f8e2038ff28d47016435147e181b63f8a3ecc4031ef11f461528fde8f9f10247bd46df81fa1b7a3e5c0831f691f160268eee8f7707247fd407d80c201f23dcc06102f11ede0e48fd48f6b07247e447b188023f72047c083011d01ce029807280df014c037407580a601d2038c05300e101de0298076833302140cc425180ae0942049c0830125066e042819a874701641d143a180b20e82045c08301150f2604383c8873f01641cf43a780b20e9a1d2c0590749095e02b825684a7015c129425580ae09520a5c0550295051e02a8146829301540a4414580aa05121e3c087078d0f2e04383ca811b020c0464091810602421e6c087079901e602e80788f571f643e747a78fb21e9a3bbc7d90eed1bc63ec86f08f3b1f643ce475d8fca1d72353c7d10d4d1b863e886e08f2f1f847e746a18fc21a823a9c7e10f691cde3f087528e6b1cdc39a471d8e6e1c723cac7970f291e0e3cb87828ef31e5c3bc47738f2e1dca3b0c7970ec11d463cb87508f531f143d847a38f8a1ea23afc7c50ebd1d3e3e2874e8f3f1f143cf46218fd218823c5c7e90f551e263f487a28e671ccc3dd47878e661e2a3b5c7330ed51cfe399873e85bf1e2416f473b8f121ee2393c7b70f0d1c1e3db87068d4b1f8c352470b8fc61cea356c7e30e1518863e5862085bf1c9c16f40178d5a005a354c6a9002d1a9e35380168d4b1a9400b46a18d42005a7b2c0ff00aa3d92804c1c72011405607180431ebd3e8602f8fa09dbb03cc76e425d80be0972132c05f04c9098602f826084bf017c12f426380be098a1d6c0610759056e02e815a82c301740b0416380ba058a040c05b0101057e02e815e82bb01740ae43af80c20eba809c3711dc93b6e0238edaa023)) (q (ReplayFast.packedGroup 6 0x45a290ac31f0c5a12723fcc05105e20a943fc8f74a4230bc47b6520b82ce145a88ac0c5017e059410888caa1271a542865085811a40fe81f811e9d2b3dc43fe84a30fe52036153829f18d2181462646458c8a203433a885d00c2016c40788c580b62312423c67500b6031405f88470422206c6f388c5876e22be1d98c5c908f19d4030805b09522314457859d108d22be42180c7017e018402d88ed05aa0b1c62683b71c49211e474839b101f3f2462f480d8c8a203c40684a1018a02fc0b2821100b6008400c813510ba211c84288af02ce2fea406c80d10b921a600a80072125203606280bf101e0594108864500c2017c02e8e9510d214344239085240222bc0a1920b101a164c2ca862b0d1e0c7a457c05d00b6302a423c06100ba0edc6bb816b1bb1203606280bf02ca084403088af1082211c406839b1bb122be06280bf02ca0844036908503f2480445788e8a10b016c61548af80c2016c1cd8c86901f19144078e95018a1a4c34c850d095233fa407c0c7018a19cc349921506ae22bc442880f067a12a42868e44a0f300dc038838f0e161af25f9c06117e60edc1dc8d2297e7018402d8bf507662fca465c05d00b6232a7acc143180104f609f813d1eb13f261db83b91c953a56030805b1d2a0edc64a4cff9036107c40f4cfb86ce4212391c723059121a6062864b10d131ce385838c911b2234474824b108521a6323850c8c8b21a432248cb914e232c5f8805d00b623f60b38c0091970174453805b183d229e453816b02da33ea453ccff02d2351a375c2570dd6052a44bc021003204d2434c67310d1224634c843a911705ac6de4889817e21be306843a90d3059406280bf0d32084421d88a6907f017402d8c0905e231ca406c1f9108519b670f8e950ace3a8a322c66f0d26018402f880d095e12a4465866d064220fc444888b10de165432285c311a6231431f92108c8b1914030805f0b2a170c440921110d1222e030805f111a222c44b88910c7a165428a85c3114744543c648898ac6228c1258888919712a42578693242a41e446588891121232e3499079242a0314254850d018e3f241ab8e4511fa485c321839b1195485e19e88ae91fb0cf447e5079818e018402f86490b26165434c907891970314286805f11a6231446585150f1a3ad433d85671c3d3f260308e5a901b1a4c3399215101a206c3498823067a3f247935215818e031402f805d062a193418d82e106a9484e7e4867ea42319ec7e4cfc90fe1483e1338c58a41b06940de520b83f22232900c1f91189177e030805f0bbe1652798c05f00ba0d1c170831e9bcf018402e805b1aba317c0b58db6917f09ac1348de6914f017402d8d6118c605ac6dd48a380be016c45188a911d222fc4658891087e191428a878f0f221db43bb846108f20ed462448a390ca480445388a31e621452900c06100be0e6c70d4f31887e1e443bb8f3110b92226442888d11164804444484584d2324241fc06100be210c420883b107e10fc28a878f0f221db43bb8efd1e620e1c4238845241314f42c94deb80c2016c62f82691bd5481e030805b18be09ac71252058032008c11f5203a35e4342900c43f1e6214543ba878ca33702fc8cd51ff8d821d1c1db839f001201c28fec5bd0b7e16328fdc29f213547e614f828c8d471a8c12951f7822a042c0de51f5852247ce1708336a3e3078c8f7c48d030205728f6c2a704a547ae2119019a0321d9a8f4c57d22e5479e061868f0be1479626781b0a3c73d0412e51e18982066a8efc085066630528eec45523b70de4317417182e205728ecc4d11de504e60db8138a3af1a3c1af8c70a043073c07f8167204147560718ed8a3a701342af51d1837e070c08481b0a39f16e48e6c37907b1472e3d48780a393017406551c780be032a8e2c7d50f36154a8e1c44b2383196431751bf808a01fa8dec387237714d42a951b982aa196422984d521fa12728dbc3850aa546d60ef912ea36313948d8861d0c3246ce2d78f470cf546c627282d7235146be1c390f6a35b0f4c1fd51ab8a520ff28d4c4e50985469e2e285370b5d469672a8c69076a397a8d1cc3b1c020ed470151a18f3a1f028cfc24b1c153d367a68072a33b106c2fb519b8c0610ea8ccceb50cf9465e3b98460a32b0f1475451938ca214228c8c5350aa9463e1e284c29e3b191478e518d878a16d28c5c44d09b546262b6862e8e571acc2fb42f78c720bda35bc72b0fd90bde17b86610d6e1f7a8c3c773230b1f74757518389ca13123d5c7ab0fd94606159822504bd45fe7a78144a2fb0ab48b9517b845645e6116862ea2ef3aa4270877d0f1e145a8bac68f0bdd45ce10e825ea2e3101c1b583a71fd60f328b7c5210a1945b602b82170d4145ae2b383a4a2d303fc7b85167a20a0f7a8b2c08708121e5a5e9c0d301ba2f4a8b0c04922c1458e1f183e919cd458607382950151457e0f283330359457631d867ca2b703c48acc1df0195455e078915583c2032a8a9c2ab0526454610f8288a29f339401c8d20a29b011c7af47e78fce1f4a8a5c5351d85452622084c4a28f3b0432f437588aa12541ba862ea28b114c867514387ca0f8c65451418bf244fe35987daa107420c1cf461b9f3a131217cc0f301ca32ba17ac2f50c360be2687c29f0546343a89ec3b7074944ee26083c6a273013409a51378186) (q (ReplayFast.packedGroup 6 0x17c68680bf087618445f58d1485e70bcc1da8d2705e60db44448be897d709ac4214be9876a0edc692436f903601b4421436d85e60edc28f85291a6d0bce179869b0c890bce02d8bfb00b62fe45f682f3094e2fc410d816508de016c5f48bea85e7147c47d421b97e62fda10cc21b04321882177c567054e3df43a283a700260dbc1b68f8905e60bbc32e86210fa52fae0c88bea97db016c5fc851f00b62fe406288c58c8a231205ac0c500b6144414c8e950c8a02d45f88bf911f606445f588c502ca016c5fb851108de2fec5f4c05d00b62fa40e480bf0876017c5f6806117ea0144308919b17de2ff468780dd081e159c60a83a7001e004c7b84c158e8e1d147758f7d0016051a47dc4bb0de3240c25c40b58a22191474a806100b602d42b2d03518bd02d62b280b50c8a0cb22b2c2991d2a02fc02d8c63087614663068c66816b191414c8e95016a02fc02f805b031a318c61d8c2f0876319c8cd8c690ace23ec2cc9204816b3a5414c8645016a016c28c87910fae1bc40b78565031a062460f45658cc6208205ace95017e02d421d8607016a02fc21d86130ad215923a8d20f189115a632290348acb017c02e805b187630046348c4d042e0724207856704ce03743fb91f8827b1d443ee40b580b60a646478c63045e19140c68c7906ce0104648813d016a315c30783998b5616a4080c53d0abd02d602e805b180e072402f8c45042e099c06e80b5020104f602d8083010a2f8460a81b70fe9040614f80510da61b648fc86a51e9215a42b2810102060944310813d0fa6197441040b580be016c622829f00ba301c0628051016a103c1cc84071926094c645870f0d4a03fc60a84d123ae142a3f4c0850fd140868fd8dca9d2b408432290351d293f861528fe08bbf017c03085910b86191405f805d031a48741da8d6f1c2e3a1c21d860b0bbe47ec71a92071b9d4876322805f00c216442e180bf00ba3a4470d8d770876182c2ef91fb1c723764903c0d904d60a7c0b581c91fc220841a988229e03181c21d48fb9e0223ea810d021240e0ed46935207a04216560308d308b2316543118590a0430a6432280bf00c2481c69690210875482e1f98caaa043017c0308d0d1a5a184468a826b2041481e14c83b5111234928fdc0c5017e486a810c8491e033c043314d7d839235f2798c8891be53a5614c8e57817e0184674886f1be7394c1da8e5c99ff0f84030805f00ba01441da80371c0635746db82a701ae072403786bb0d7a425c3648e5707e6023466e4ce99cb232261da8e4e98ff1844700826b1c4530268fd800f074d110e03084431cb1204e030805f1c06481c3088e5c888702fc21d80610c1a397214cc06100b6110c407844310260ee40308e7d0532191460484b3018a482a35ac6630d6a3bf2604c18d18113046372814498130a645ffc64509710a6640983b90886018402e829902ca23046b5816b1b91230606280bf04211086030805d1a9205a468142999026110c20c842111822ffc23783b900c2017c02e801900462fcc6b58e11032203ec6e487b70dce3bac36486c11f963e0c6f98e2f04720a640478ce897ff191425d8903889611b2480c6330cf5237e1e985c09183204c1dc8443082a108420f8645031a208440f86630fa61f7475a87950a2e1fcc237806100be01740288d6b1c2221e479a8695104521e617882a51ee9204e20f844300b601846428879082a108432280c5102605940c6819117ea3094460846f118b482c25948c180b6018402e8c05039203ec02f8c41018e03147b882a7054a3224636868f0a160d5425e83332042304243cc05b00c2031404380851006320460884d12439204e030844300b6031405f881304223092409c0610886016c643805b0886018402e8c050392191425c846f0976017c620841508321084209887910262fd407d81671d2a0a9c14f8c890c0a314a409c8c103f2204a460c05b00c2017460281c90c8a008400c83fd025e017c030805b1882017460281b71822180404280ff064e322417682a71f1121e620f88788d57028c1fe4443882a108420f8645076e0ecc63f89010cc61f543e987dd0eda3ad43ca8f31118a230477e846908c2145c30c84450886110446f86ab02ce33fc40f46ab919e200c02f805d00b601446048bff0a02240c33f867b03960a942b386ab074d33fe0b281c9028e1bbc3a583a70ac616a2462c8c507660edc67f84a3031a031402d8c7b241711b4226850899ff107c63f83b3076e33fc905805d00b6300a905c6451202198c3ee87950de6482c0fc816e98ff31fc798521d8d2a142a798c3b700b63b8e1d98c7c8bbf193c2ef4c7f87660edc062805b0d2a31fc2868c7a98ff0edc1d986951e623b8c63f521b83220842771c3b3076e105420c8421083e104c32280c5017e016c62e8c7b1dc6134425183f50422204c0fc8c2298ff108420a83b707661a543008f31097a017c02e805b187e300c63f8c0f054e014404280ff039e1b4c37b819a9e63031402d850b18f53b8e02d83b300ba0edc60184bb09663b8c0b2818d08de121c6118bf3039203ec0a386e70dda1d5439d8f31097a408460784d118ee45a61b583c69e63016c02e8c030392017c61f80c50042142c33b9169181e06c479887f918d63fcc63f82a72433159c2ea5169810a1f448b48c6b054e1a3c63f5217839e) (ReplayFast.packedGroup 6 0x181c030805f00b6164464b8051054e159c474881d10020e9c3a281f71ef914660fa80bf043610ec1b7805b0a31086e1b7806100b6086c2ca8c5e84370dbc10d8855031a19d405a84df00c201740fa88409163018402d8c2318520ecc612485580c2016c6438c7d07663242410c3b31889204e5f083b317b51fe662883b318ad07d61b7806100b607d43fc87fd8a5a30923fcc05b0ff214b461147f98a520ecc02d852d185107d61b7806100b607d462f8c5d076614a4631456580b6018462f805d180211cc20680c70e961e1c1d384f70ac6159c33b87f918d107d61b7806100b607d45fa8fe3190d110e2948c8283eb02d41b7852905de11cc0fa42ef80ba016c60183b3180d07d60fa836f0a52086c010818d0ac907d622185290d3a1a5c33988d311a218cc33087db0d660bbc0fa421b80b6086a177c82f0d5621520fac8cf0ffa02d420681cd06de01445fb88b1031a106c40b85f703ea0bba3fcc6030bdd110e1b7806100be016c6208c3f076614a4622436f816a137c030805f06de1fe41dc88131c06343470c8e1b031a14a42214813904214a4410836f00c2204c460888923f63762460c0611e61204e41080bf087610d43fc803706de02d403081f1118237cc4098de7233633fc72f48c1839a035c05f843b086a018402e8051118233f4698816b1916466c3088d331a2a1044135806f0d7645943cb8d2b0106482a460c4df0ce60634030805d108312ec69784b890431fe41dc836f00c239646968fe31d21207e17887b4903705ac7c5806e8ff30dbc05a80611c96348c3fc881b103e14b46e4481f80c2392c73f86751cf6348c0c6805d1ad605ac41086970d3a2fa4411881f1c5e17d41af83529037018473d818d00ba35ac46085690a2605ac40d47f980c20dbc7258d23031a02d426f87f9088639fa40ac53d0ab51fe61b7806100ba35ac2958dc902d6104c7258d23031a39fc1dd86750e9e2084232c7db0cc50dbe232836f00da05941db83b5016a01743fc8d6d1a4a11cc69b88408ff314a4232c36f02ca0edc1da80b509be017472b881508ca05ac2218d6e88cb110c8fd8dce888719d478084b886df1fe41db83b5016a103405f806100be016c0288beb03ae11cc1b78ce91be63804221843b233618448d28e230ace03641358c0917d9110e02f8e0108e6075c2068051085614ac2328db5094e12c406b88cf0ffa2fbc46882ef0cc644fc2fe436f816a0ed41db87f917d6017c1b7818d1a16349c40a84a71a1e2fbc689436f816a0ed41db87f917d611cc0eb840d09be205c1b78443085634dc69244438fe6017c02888150886384c7438bed1d17343c7184443902e1fcc030805f00a23c0470b8bed1c6a182c2c884431d153c06030805d0cea12ec697c46b1a5d205669288891a4d0dbe05a83b5076e1fe45f58473081a02fc232843b1a4a0ed41db80bf016a10343fc8beb08e6119421d8e8709be205c1b78f6a88cb205c0eb8511094a127c41088150cc61f543b68465088a11040a38e9589e61e1c377436f80c2017432a849d08d60dba5f5c0bf00ba35b46b78beb1b9714a421d4beb885622223fccdcb17d63ea41db83b5017e018402e8ce91ab61fe421a816b0a5636d25f5c3b5076e372c5f58165031a1fe63fc8dcb076e0ed405a80bf00c2017c02e8ce91ab6380421b8bef0c22388a3fccdcb076e0ed405f806117d61fe40c684a7086a33a25f5c0bf1a4a183421b47f9816a137c2378dcb076e0ed4206806100be017474a8e4f1ada384c33a81d71a6e12ec235849d0cb21944810805101ae05ac3f988210ff22fac41145658032159274ac0bf1a6e10d26e5c3b7076a02d405f806100ba37cc6938e871ade063421a84730a56373c0b588171a6f127c44b4bf7916202fc02d8437119e106c5fb4d2f893a19641944d0f8c1e2fa2645c05f00c2343414f82a71a2a34cc3028be898ff018402e86290c4612725fec52b11112fe6316862709392fce06380c50d2e0d5a5f7c40d00a2075c23987fd17db0364135829f0f2e3dc435d800500dd2fae17783529017031c05f90588fcf1f9c79644438ace2072179c26723f102d605a852905e6016c221880b191e0ecc63d4be9818e02fc16a480b8a3e02d22efc1a523e5159624f81348887016c1798061016a147c64242f3816a0bcc030805d08860ee41da8565095a14a47478d730a4237540b5880a8acb0ed41dc80610aca14741b78e5a8acb018401080190aca33a2221c0b50a3e110a2b4cdc9076e372a221c061088639f22b2c18d0269110e1db85291d090dbe0c6889686db393c28e8e50816b0bcc05a836d08860edc1b78e56888702d41b6844311d202fc02f805b0ad2312463e85670766159464b456985e615a405a844311d20db402f805b1876159c634919b0b2b22bc6314443816a0bcc1b68595088602fc02f805b0bbe30ec62e83b318c610ec3088599189a210c1339205185d177e2b482f28b2b110c05f806100be016c2c88c7d076615967808c90888701841db84430bbe37ca221c3b5076e02fc0308443087633a41b7c18d06dd110e030805f108601b440d818d18fe33a21b6c2f306da1914030805b0976063462f8fc908850db62b282f3016a0db41b7456585e61914030805b0ac90db6094883085e70184179836d17e634b21b6c06105e634bc28e80b505e6165402d806117ea)))) (q (q (ReplayFast.packedGroup 6 0x10841b68017076a02d4120819102ca03ec05f8dcf1b5e19d47c1826b053e1aec372875310920b2483987e71b9a370c425851d0d1e10ec6e885f3081e4862210c36d002e0ed405a8165017e014428c84210a5210ec30980bf0876183471a451986da005c1da8529017e10ec02f860d1c2d0dfe1bf811e86db005c1db83b5016a09040c8816500be0db470983b5076e01442108e8b076e13a61da8e868843072406b80fb1f0609ac14f86bb0d7e1b947b087b707360e5c84c437f88be12ca1b6c3b500c215a2120c241016a046c465852d2229090600b805b0482165402d805d0482300402f8c3b002e02d408d8c6718ba0d9c1b686ed0dde3bac39d874b06fe065460f87f303921084288851d0aca3192210c05b00ba30040e4801718ce017c61d80bf00c2014421d919b101a18448d28c4d081e037405e437f802e016c62e836718ce0174600805f1876031405f80610a5610ec8cd85f3101a469420785670baa0e9c33b846f08e645bc632436d80b609046338bfd00b6090400b80b500ba300407d811b032a307c0e4814708de11cc1b68bfe849b00e404180fb03920ef406886cb0d8e3dcc3538797049a05121b6c05b00ba09046008017016a046c0ca881708e61474632424180c237cc12080d701b2033c00b83b71a1e38a466890311b55090600b83b700c233a405a8241002e0ed4063806100be37cc7008f831f9a388a120c061048237ca164c1d708e6051a120c6bb0dca005c1db83b5016a01747278d5b01f60904295836d1b6a11cc3db4241802e0ed402f8e01076e393c3618725017e018402d843b233617cc30891a51c460a8c13582c8802f02fc030801704820dfc7e48df3084239621bfc37f04811086297886e86fb39fc1dc8e9084830184120837d084236c2221c529086910866878dd886fb02d4120801700c201746a480fb0236108402f8da51f061aec35e8f4b0d920364019811f088637546e4838306fa02346658fbd1b3a45b404387fb07e6374a221c06108260ee42b44241802e018402e8241088613a40e48d73077235aa274c017016a05b4030805f00ba146470c8d731c6e3e0c135829f0fee13a228cc017016a05b406b806100be0ee414c81fd0e0a1afc28c8f831c2114660308e2e8887005c06b80b50066018408d80c700be0174221851905321ad47018d5d0392206c0e18fa51bd51ad628c8299002e0ee405a816d01ae018402886b5039207f43828f730f760bb419183251cfe12c442342998a220a6235ac06100ba343c6bb4519848201846878e908887090400b80b500c2017428c84431ae6365c89980fb02da00cc37c86e10239110e00b80b502da201c1dc8443095a129c258882d105e1ad441a45198fea005c05a816d01ae01443ff88191002110c2888519039a100c812481980c2017c6878e1a90030084152915f00c2343c73c47ff80421fd4030805f1c321ffc152915f1ced1ffe02e80611ae6017c70c816d01ae006401184e91f9637d43fec293047113a60e480fb02da035c01980510d761af436086e50f2e3d2c38387b7023e07f4237845f0a2213a432284b28a33201c25684a7096220b44178835087e11d631b84790ef2432a221c2991061090612081c900ba01840e68d750a46017403080bf087618346bb4241802e02d405f8529086a10ec120844307c20184306861302da00cc6778e39077a3ecc7c14443817e10ec21a83f300c2183430986071d320a9c0b680d700c201447468e39212e40b2120c0bf0876018402f860d1c35005e030805b016a317c00b837f184a0904221851100b6018402e8c05039203ec0b381471ee61c1406f81fc8483016c030805d180a02d462f801706fe30940e480fb02ce051c7b987050dda1c9477586e70482320c06f81fd0533144c14c424180b6018461280bf086a10ec2f9824108ea00fc63a447587c21b2402d8061077a2f7405f8019014a017c030805b188211d414a8c3118a6099c14f80dd059111d605f8019052e0292120c3e10d92016c030805d180a309407d805f1882046c06380510032008c88b847117ba0fcc63a8c81007e0da404386a9042e0a2c61882410c1a415a238c039077b0344046437f8a5a47ea1b7c659063d086e37086f8802f016c0308017016a0174602821b02ce1ff210dc21b00b6018400b846f016a046c1b7851f0d2e321441184f121e620621b7c69b096d086e05a805b00c2317c00b821b0322320c61280df00ba30140e4851101f6017c620805103fa1c147b987bb20e60bb45f98c6c843714a400b41f7807203448424017817e005c21d860d00b6018464341f58ab604f6314846c802f016c0308c5f002e19d442a401780b6018464180b518be207402e8c05032230940fa8513080611c423a80df0392059423780fb00be310408d84b311e204f401f88550cba1f4c10c801711da106c45a846d0c4a18a422688d709e223cc030805f004a0fd41ef85a90bc6165a00bc7ff00a217cc00b88e50b3223a4446884305da09247b64017870a0dfc213876b002d07d6030805b08de02d408d80c5118a321209ec65d027a0ef205ac06100b602d41b781f5043614640fb8bf5031a200440ec46f0ce612e2400c05b00c247ec612818d112e0cb42509201102d07de02d888918fa222420680bf0876017c02e805b06ce2fec605818d08e647ec0eb8c2b1892) (ReplayFast.packedGroup 6 0x14d46134c31a1f61552616d1af18531f543314c138786304a613c6331d853096333862e98470d8428d4c218ca212ca60ec2ab05a9306e863876d0f5a118430e85b49827304c4be853512f1306611f829a982725f42da87af0f3a25e4607d1bd12d9302e0fc8908981308941598290980f2b6456a8a6d159a2a8420f8e9297f70f3c0508bfa964b2c942e78b28980b09dc0d480ca98072b3c2e78adc97ff0adc2f64bfb97f606ac4b54bfd92fe436c4c14bfb905200b413d896a97ef3cb429a8bf5a15216d2107c1db041d2fce06d91ea97df03448214beb83d641c25f4c0dd01150dfe068837e97cf036c8ff47e381b61f8a1bec41306f92f9601d808c97c7171c8d84be183a647825efc40f22d50abe157915a97bb07848b74bdb81ea3f1a5ebc03901152f5622390f497a7035482e47d981be1f623e7c0590f9d1b7e0b686de8f9700c43e547f987fe1fe23a9c18f0ea51c960f38724815f079c0574b4d85623efa0b8c1dd02e12d2608791f091e70cf479348f183da3fca3ddc0550f75023e067808e901b079c40648ed80864752474c5bb1e2523961598ec4918b231446880a891af43cc1ed48d387b60f640158377219e0a3a468c01f07b1233e29b85b4919b159c35148cb834a1362462c0c3051600ac1ec48c1856e032a45ac41d0a2922c604388cd1d52237244bc1a50ffd223610e825c91130b8418b4869a14a3aa23b0c7610f8d215615682629097009c00d823e9093087413048478f2e003c1cf48438c56164a420c5ff227e198a41fc0d90d4520d6316831a90633d3c038482f856e16f42f546a390d21a8a416c1ed0d1e142a411c50122092086026813686fb0edc1be481d90362d342e28b529037172c2e38b489033195c29e858c902f03b416a481385263bea406c11723c9202e02d80e3201d201e0c090149007085c15282509003038c83f47ff889a135a3fdc54900590e5e31983968ff30da41f183c68feb15d41d647f3844a3c2a3a9c0eb01011c96268850a8df3152c1e885c08dbb07a41ab456d855a097a2b4c36708020fa401e90371dde1b2c0a08745073d1596076808088ff01fc00f8ee485df18d429991c50cbd01462b391ec802f11fc02880170aca0ed402e80bf05de10ec3068d6e8acb014423f801705de016c02e80bf08761834605447f8a52005c02882ef80ba0bbc1da83b71ad910861d98c8e877b1e3c28d43978d7219ea1bfc03920890bce10b82f2848319d42d54051848201441b6c67306590a66347851f0a1909368a0865c816b12f428440af89a206ba028c36d048206440b280b501f6005c05f805f00b601442b2829908fe15b436e81c90a5210d41f083f3015e30fc6288bdb053e037423886c90ad102be05f843507e60f840e480fb00b601441b3803f072e137c322824d017602bc20785690d920ef45f2919b17cd093605f843507e6016c126842117c9093605f843507c2072402f805b00a20344126837f189230e4151919b18950e5e01f836700be016c02886f908e60e5c5f1824d188d1be60e480fb00be016c0a386e70d920ef45ea8bd717c60a7c20686c28dbb016c6158421817e10822b6c01706da0a6423f8565048206440b280b501f6017c02d80510ada1b74203836b0df230fc6118c5118d60a7c0e480dd24211be607d805f00b6014401f86f918363074610829f03aa41cc1788f6d0dce2f4c35282171f7a306237cc03f01f6017c02d805103921be46278c3920e60bc415286e71eda1a94068821717ae3ef461646f980be016c37c835f18791be606e81c901f6031405f8051053e3db4361846f08e620fc28e850d0d2a10ea36ec05b184e31541af8c6e8adb005c1b6829908fe1594120819102ca02d407d805f00b60144011856d184e310c63b8c5503920d9c01f80dd053e15a437b86c90d4a085c61986dd223244cc60946dd852e022c5ef46c3839203747b845958472157a2b6c01704820db414c847f0aca06440b280b501f614a405f805b087616540e486c30ada03743068c588d87183402f805b18b20a7c624459580b61834615456d817e10d41f0843b06d6101c062805b00a23dc42b4846f08e61d541e384bd0a12183464a447f88fe021c05f805b0ada0fcc294843b0c1a32322b6c0bf088511fe04180bf00b62f94210c60d1b950a6600b836d00b615943fc8241032222c40b280b508fe0a64210829f01ba031c062805b06be31c42b691df0d2a0d522b6c05b18f200fc1b381c9084203ec02885690d923d2c3528217186a047c1c183bd1f7a204a2b4c6e70ad21b4a14cc01706da108402d85650ff20a7c1208191116203740e48165016a0ecc14c835f0b2911fe02d836d0aca005c3fc885504820644458835f0ada10042068c71191e147c23f456d80b60db42b280170ff209040c888b106be108414f80dd0392059405a856d07660a642cacc6b03fa072407d805b00a21c142ca8f73010a1eec60786b585da446a2b6c1911162108414f80dd10aa19d40e4816501f6016c0288c79007e15b42ca81fd0a220dfa2b6c803058e1fda1bfc0fb1ee21e5c23786dd06fd11fe02d80c7018a103c2068c93191e45d47f9868f0ae615b417d850d08fe18ba2cac7050e023dcc3cb8569872e051a2b2c36d1016343c42a45199dda0e9a210c05f00b6208461f436d8842005c1da82410322017c6d1836d1016)) (q (ReplayFast.packedGroup 6 0x1a641e18aab15662fdc55a4ec3955e3b0c5484fc7840604d27dfc6610faa3e963b6877d1f07118c84f811b032e07027bac6170cb93cc60518c390ab63ca61bc83de9c372abc70d8a909e373c4c7574e97868e3a5a789c7d50fba1db4785c79521813c0634a869701461a0c41783df0a7a0ddc31786ab066a10ec07981be9d8b1104677877f0efa1dbc3c790c09d870f0c34e8e1b95b22aec6778e1b0efa046c3c790be9d6f06740654e998d2e2aea17bc2f712d53a5e32986909caf193c2cb4e3986f2156a6fac2911bcf00ac1ef42f780320f0c17b8de71bea395c71c4d75951235d45484e93a14a33ba622c7a906723112746c3191d17078c08781ae9cff0cf451f4e7b8e5a29b273cc0f30875395e4be89810d2e09ec13b83c312fe25d44bb8e570ca2194c4b989691d523c6c7574e579de20f0c73c8691068e25a475787d50f5a469c2da8e5712f539e61e185c3105e16cc1ef853d0f5e0ddc3eb862f1d5e0b844b44e578a62392e32785970d220d1c12e4df59bce0bdc00c83c31bea38e64be897f1306436c2e387a90f5a1fbc3df89810c6619f41ad85f89c3733bc2208f289aeb35d454b4e19a1b6385e31990aa9c272acc5f18ade9c231ac43d74df5878625f46fa898112f214d42da87af0fae1974757863112d20d1c3484df58786170c34185b307be1ebc1bb83790fae18bc17089811d5e25a26f3c2f70032379a6f9c339032e0cda6f5c59b0a7a34da6f3c69b0d260f0c692897c9ba7166c40a4dc98f5a36963df85f69b4719d460f4d9d883e17da698c4f11a61365e55d8ad515b22a445578acd09ca33bc7ce8d778c76172c33d4d7595262f8c5454d73a22617e4133856a9adf35bc15f829b045e155c1c38a6c9adf17fc6b6c41f14d935ae337855a9a9303d416a4d2592ee34944c14d41868a0c6269bc6490b1934c61cd8e969a5f173c8d24d2b936e2f8c4d64d279c5236ac2898e2a9697171c2e78b4a9a4b25d45f1897e9a1b00f402b8eee9a170ddc014864b19ff12748ee82e102b533f62e385cf159d33be22091a899d32abc55d8ad715b231e62208c792351332e23084790766145264bc02d05d2324e22b862e991712740a784ba99073ad47cb4b9789e22e5a640c45702ae43aa605cc0b12ed31e631990a485ef31e417b4c7d8f063aa263cc2950c260ff217bc01907be0de417b8c778ab6157c42cc29718710bde13d801907be007c11f83c300323bc41ef802506ee0de442c8699053609dc04d80cb0d3a0bda5feceb511e50bde14d809b05ee07c48da81dd066e189c24e897712ea45dc4b942f785ee07bc19c832f06922ff261ac0e11fb12ff65fe862f0c6225e429a85b50f5e428c4c04bfd955e2aec56b8ad910fb13943f342f784f609dc09d81e9066e47d434a82d9130626044b4833d05ed216600c83df06f2216414a829310fa157c1fe869517f9216600c83df06f209ec42c829b186a31d62ad8c398c1a0ff261acbfb07bd30c63bd878c97fb18344ba897712f2260c4b684e51d120e1c4b84bfb803e08fa43ec42b1a81216600c83df032e0de41e182970abe2162432d0a5213d21863bd909e90b325f44b8897512f2427c29a90e30f01006600c8bfa8a5f03d41fe4019879e028c00c8861033e068c42c8865043e310c02691170a5e1aaa432c18701460a6c7f4842d07f921860e081bf09ae116c430829b043e01346214861830e0aac07882911fd200740ff813490b32ff400c83cf0346134c4308859056a446c148865322f521860518a5710c2219414d486190c21a7a432c3c3045e087c621823714ba296452990db0a6a30c2430c2ab0522199c8bd48598146218442c829a90c31a4c604821f0522310c15b82370d22194c32783250b4629544d2919f1459216634982ab052230848bd41878046031c148401981460f3c13b81a504f643c48a281bf09ae046c08681710c4a18b419b81df186a006402f8135030e0c6c1ab869310c221f44328859230e444261ac02d055e309e026829a97fb0f3c6138bfd014607040df84d7021a1a7461c801d186a049c1488c6f8192084261ccc43026a07fc61c4c27879e2ff405181a3033e30e41488c4305560a6c11782370d2a1a646134c5d8a363bfc3314c2794ae29745298c2714b530e6011821f1fce0a6a5fec0a304ee06948789145037e135c08681710c4a18b461c83370d2a1a748da81df0422017c1ab818706352fee5fd8bfc98ab087c2af4c4f9e5a197431b8aa697fb2ff44b54c4b9dca165a624c7730fba3cb240dc81b169d310e14880c7005931062e383528d7318cc35c8f9697fb135c3168337067209ec22d8629220a0f3c1e18c4118862ff434d897d130625fc86d85c70f521fbc33e86330c7a2a925fec3cf18860ce41e1897d130625dc5fe89730f521fbc7cb4c47a1b6171c3d48c458fde19f2621c3c30d260d1c4be8829005a30f44bc898112d22fd629a8bf51d5d310626b862d066e0ce413b91050d3a1a5434c8c391052032c1a2898312ee26044b989691f2e30fe75b8eae987b08dc2af4bfb97f625ac4148c05085a026c1fe4c39813630d621783fc982701547ba4bfb97f6304a2dbc6330b9e14dc85585b69827304c4b54c338faa3cb2609c3fd079e304c61980bf0876183434c855b18fe12ca42ec01710b930ce13d81ab180a00b407a82370535304e6098970984f) (q (ReplayFast.packedGroup 6 0x3bea641c2e110d7195c18d44678d3a119c60d886b0d3228a2435c46718360f0c4358963034a451434c84d70c5a428419b87a906721fbc55f8aa51f2e2b7a435c6991591119e60d89eb08ce306c1e1886b0d3a27c44b189d7206a27948a2833d0fa6320c4f0486b90d60b8442789f112c606948a2833713c20ce41a290a1225e1ea478a87ef1f2e2792435c2e11cfe25e443581a5066e0ad41a2828b225e00747e3c099037e3f1c0e0504395be173c56850359d5e275a818c5cf157140861bb91da9fe700ac00f8ff291a314dc2e785ae88cf119c60d902111a223144b881a5037e07040c4813488cf306c80788c5078627ac4f389dd12c60e2485081a503821ebc26b811b0ede10f4233502d834a165c31284d6a04300a41ec500f91a20f640158ff386f21652116c22d18a93f8e02580a69f7f10647274f318712154c7608f2c986743dc6194c7d86f2153a60dc6950d32006460d8c7d12f93c4e29e85990ab9306e60d801918fa0f0c4c189810b6e25ec780c53d0b32156a73fc45b0356135a60dc6950d32306a725c3891df9306e1e1801918fa25c44c0897d130618cc4b789790712306a70bc6550b19365e17091269a5f39fc56c4d2586e20f6267fc62d066d31f60d284d706ee0f62613cadf15a234bc5384c198d3a12ca602c197098d20a621d86aa8c63194431745b384ea25aa17bc6550b2d09d613a82f7004a3bc413d8ead0b66028c355846d235604a409283df06f218c42ad8f310cde16a425c843b0caa030467f463184ea16cc01282f704f6028c35583df06f23ab42368129235618c434184b90cce10ec31780f3066a06fa341c699097118c613a85b301461aac1ef91ab07861284341843b01e606fc19a91dd0c6219444148f1297ef04940164683814609ec17b86ab0c2630622d9c27b04ea009417b8ead0d06309c63e85b30d3a1a5c8d584ad052e2fdc2af82e90a7a0cdc19c897d1302260c67e83528b6709d46138c7d04f6385c01282f71de230144be869f12fe12e413d8ead08da09dc1e18123005a0de42af855b052e0ff42d484131c96170c6e485b298fb09ec01282f71d5a12bc6924c0584f6009417b8ead08da1a646cb84b902463012613c3c312fa31f434e86970d36309a63ec97d1e0209d41e1897712f242844ba87b318fa25ca789cad515b22b5c55d8aaf1f4629b2780c27b04ea385e01282f71d5a365e2518d259e022fde097846c8d0709ec13a802505ee3ab413a82f704f600945fb868308da04240d7802d025e03041bc84ad0876157c14b83fc8d072fdc1e1897d0d0612ac34b8c26988713c41cb4c279302260c70b8fe28d0709d45fb8333066a309c34f86830d2242743188c4298ef13843964c4392ea25fc4bb898112da1cb427089728d071a0c8ed83de984f09d44be8bf707861a4c6924bf784ea0bdc01283c30d2a1a64613897d1302260c5fb8978971f13ac5c74c2784f611b40848c05805a0de463b48299b2e42ac7f142f7803e0f7a13ac44d079e135c17b81871052028c0d1819f218a09d46214829889a135c17b896a84eb087c13a829b019603d435542f7879e069441482f6915b005c45648ab802e22aa3cec3990ac10bde0d5827b089a3014016809b07fa11b407a8c268033006417b80a30f3a37d478081b1038206fc0c48f129e37196c34f4f13a27204d414d801d1e170aac1484f0180520f7a6fac0c91be93b0e0f283549d6f1df48684e998052007c09a4e1b8882384e05188749b3b2b745608ad314e617148d38f831b3937ae79b8ad28f3b0bdc00c879c9adf1aac15f8413108134ae29486aa804b00941ef48759e26198a3cec27707861e747988e991a5621d46b78deb15262a5c70c8a949bd7028c1e184411e1616d430b8fbf15b6436c56f4d9795b6384c55f4d6f95662ac470c8ab490eb028c1e18aaf10ea2a4456c8e1b15ae1aac6b7842d1d6d34ae79885ed1de20f0c6f5869b1aea365c6958f0b0b6616d467e853715a534ae34d8f3107862ac455a8aa921b6171c35587ad082634ac3df82c70bf53a6613d879d1e6209dc77886931e020f7c1bc8e4b10cb16a42ad479d84ee0f0c7618e990f3a3c6c7f187ad1e161efc5498865152d3f8e2da85351596436c5634f838f161ef2785c0a307861ecc3c1909f032e1aac1ef80250052007c7854f1b95622ad486d87ad0f7e21962e385f708261aaa33ec63f067a19f23cec0a307862b145578a9115b21e7456b86331ade065c4324d6f8382046c883479d955e2a442208ad915aa0f0c34d8abb23521dfc3c0879d0d6635ba74ccec307861a4c74c8fe31d2e3fcc34b8f1b151a2a545fa8a329e37028c7c18441201e28ec78d8ab6a01f14d42da87af0f661f5c3b7879521823abc51c4f838882028c7c18ac89fe72aac5598bf5146d3f8e13b80a3105e0f7c32780250052007c1bb83790d563c2c7d2c3350c5d3c2e0e081bf026a03cc762c1ff01953a66761869301462abc5488ad708823b1474b8a3f0c72197c7898e989d8b2abc2208ad501460f0c2e186ab082617dc7d287be9d8709ec13b83c30d321a547618ec5151a2a2454b8a950a6a16d43d987a90f061fbc785869d15153c2e27290cd1e6a23cc0cb833923ea28ca762c69d01460f0c7f184411e163b1455b8f838a6a16d43d787b30ede1e0c7c14f0b95962b0429a85b50f5e1ecc3b78f0a9fc7) (ReplayFast.packedGroup 6 0x3eec2af521d98fe0694907921d0ab615842a18238a43b069490786951f760e62907c01f013e478263fd17518fe1a7a8f5c62b0a863be28cfc1c10f0a06fa83ac63515a531fe63f90351872183404f83f51fe6467a63fc2d7034a067428581a100320fec1fa809f0c1a156c2b086290c56188c63f90748503008c14080caa3bf3b942c840bf81e63ce2012c0bf00492c1e31986390c6a2c1a8e2c15d0629009601291a788760fd28cfc22d018e0a048ff45958056007c2a08594a2eb0b5c2595071883a107c52f4b4f95b2139455742d785ae1a4c5a74c559f62138475b4c23878a10646184b4f85ae2d3c22688970a0234c25a7c2d70d2a31545a789e513de27b44eb86390cba1f6c3ee86b30f2a277420e8c230bfd3a7e29b85c50b6135ae31c863714692d3e16b8695241e3ca42af8b4f08960b5c328919f218a08e2618c5151862131a5a7cb4f1a6341c42364b4fa3be0b5e8e28d3109421a646b582d71b3a469c2198b4f1d3e487474e841f23d5367690c8ab509c22a9a5a7c43305ae166c33a85e922ea36742f48a7f15b22d3c56685cb1cd545d65518a8115622b5456e8acf09c245d290eca7f155e2a845a784e11d393a7e5518a8115622b7453784f108323a726ced1eb083e3a7c55a8a85078a367274fc5c71d3e486627584e5153147ae52f8a6323d629926b5c6991ad6483e1fa83fb2147026421d4d319a62112c236920f2146156c2af812d24320b9c11c5219889618bc32a85a8a41f34c4225846d025a128c78090a30b2a156c2af86011f1a0b9c251844b217e0c9c317848b241e309e6138ad6a147112c236812d21464846062850b18fd483e6f587d50f5a27a44f5919713e1482e53c84e114ed0b5e5548a9b14f62aec5608abd078a0b5a903cc4113e1438e8f683372087077c0de42d38556039c1694d318d3e12e428390e31e0204a4236843d0c5218b4227855b0abe3bec1d88601032e481c56b8ab315be2a948218a711a622b42903cdeb240a1f526f5cf2d1bd548163be89eb13ba3afc4f150e384ea438a900d1f1066d47fe8f8802d23f7068477c51f99896068462591d7033a05728f8c2e705d200b2462cf170186231410881bea3db06f40e080e5042147ae20e91e5878a466a8f0c3df07f5477e227869507be0fd41fd91dd81d210ea62ac653189606748ee828b18aa45ea8eed1d7056e3a5c2448508a3b70dec01651d785c20d1c32987f3063d47560f3850891d30b8474b865311d218ba62ac62918a9471622681a5112e11b4096915b0a1a121c8cf8ef90c5616528d8c5c71201469e2508506a33f0b9c2a1862ea337138475b8ea8967b107420c8b3c969f107420c8b4ea32f14dc8c3c5cf0b61398e2e385f699c7398c72883e719c545de31984e51e0545d61e28f30a1c70fd41fd860d0ab61584314862b21c63bea851c6290a8615045fb846ca06b156c81a85608f83428c3e0516f89e224028b5d1411e59456e06481ed1e2d35ae7948d6a85af111c27882d7098544fe278867aa22b088c11c44c9832e1322883c11b215707c40de4e8f832e312e1708347066d16ce32481a5228a0f3c26b87f317fe18a462542758d3a16cc13a8de78d322b5a13ac5b304ea42ac55d8aaf07ba0ddc00c8de70d2a2b626f3c63309ca25f423681291bce24d2742c15b0939323e7428e8f076a323a13ac5b3003209d44f550ab8032225c4be85b38d3216ca5c7c4e5171d16de19e8f968b6716cc1ed801904ea16dc4f75071825212e277fcb01067a2ee22a4c6570a9218ba5ccc4f109ca2e62561cacb1e8e2b0a2dbc5b30b6e0f6a70bc6550971379e0fc8f9a988b3bfc796416f80da05ba2dbc6950b66379c2db46838c52189485545b7803209d400c85b30d3a00944b190710d06279c4f890f51d5a0f0c2db86330a6a31144f446839de20f0c306860707be0ddc1bc846d02521a0c4f885b71c2e27a2622d0c5004a3bc41e183fd08da04940db802d06f243ec2e185e10b5e311478b50fb9df2189c3f98596a1eb027c1fe50e3836e11b277ccef9066d432e20c8514a183381c1358c62a17f0b848e150ab84b2165a84cc4f1172916ce00c8897130216cc00c889707863c0434a897b0b6e260a5fac6550c5d16ce2d98019112e258a2d9cbf50032225c2d94bf58032225c4c08019112e42644bc896907862fd284cc019112e1a544c18019089a225c1e185b712f6365c1ec5097889a4216026846c9e6b13943bf87ed219a37ce6f98f349e8f173c4688f4722b941fe170864d0c5d08b6116828a98f32a2454b8a8b151e13947984467a28e46ea00ccc7908ce00644ef446788ce0f6a798c8d11e8e417263cc69518f11e861c391bd232e1e82685c25d0b2d31e634c8c7899d312a46854c798d3a119c63c83c319d131e634c869d08ce31e479890719fe60f7a82ec5cf0c7619ea798c46700320f6a749c38921ed31e67498467078627c44f189e518f227ba749d07108ce00641e18e9315922a0c82e8ab29d273a4c55b8a7b20ba2aa2749c63320fe14d47498f3114f141fe3198e9315554176220905ca0e3119c1e1898315962ad456f8ac1088241747098a84a0bb0e2423087710f52428282cc64b0c5d41161798ca0999713ac33d44678d2a119a60dc63514791de63ca87790ee618f421f84eb1995119e60d846712c6069426b86290c5a3bec2af50358c56))))) (q (q (q (ReplayFast.packedGroup 6 0x11ee31e814311e63e6423d44c588820b7e3ea87d30efa3ad46f984c4842b429c551410593c2277c251891c804b27ac01291fb020a0854251891d03f20b7c47489f10c6613947cd42df894624740fc89d71d5e1f743ca85170a3613944f889db083e48ea10ac02523f63c9c31984e513be1f9c19c8337032e4292082c02523f61dbc0828c4b032e429c4f0410585da14d425e8d9d13e218cc4f08f11088e44247cb81970fd61fb477c87cd0eee0854082847b05be1bf4899476f804a47ec547876e9e230ce419b8197214d2a3e4f089d709c2111c75790a70fa61f740cb87750f2a3c4428b8f2312391dbe01284bd23f63c9c4ef82db951e0b6a346c4650aa90096012868d1e2e112c32c876f034a278a474c4a311d13c5e34689e31e2e06942299145066e3be426d8503003a008c01583d91f8e44ba346c68d23f2278c33b81a5066e0ce44f089df221a441c7a34025a46219dc01289e322b706948eb9144804b1a34918867713c600940d290b722b6136400c869ea4633c9c8fc89e3112e06948ba91d6a3f33c9c346c9e3034a1a328ebc503216d1a3619b844d112e48e4346876e91d3475c8fc844b091223a27cec3c51e6930fe61f88f29e4f0a044f846e38786130a340c1a5050218b417082e92472433c26d85032156031c061868111a60f6400f921d015206240df46a988aa449a1c5c4e523063e747934281a45a0a044f242dd9f4e108a140c28122ea277c8fd82dd0ca2278c4f58441071648f44eb438b8a6a18e475787d50f9a0b6419b819724610b7619c834705b7278c4f58851109a275c22085350c723abc3ea87dd0fbe1e6c3b687cd0f2a1cd48de8fad08c60b6c16e838907020e2c35386a90ece1b8c08e81f906c6145c28d84e709c6038421282c51ef948f66258197246230a291dc69513d948de39b86c688cb1e7c23250a5a14a4522760cec10cc548c63be87ad098a1914618c4df0b861a4250cc0e10bea0a8c38f428193ca277c8fd82811432312c0cb86630faa1df44f08fb113c528666b5828113c6275c4f08eaf09c228643ea87dd02361df43ca8fb11862145a140c9eb034a312c6b5853513ae2784757843f0faa1f4c310876d05b21184140838913b947ee01289ee8503069478b83371df20d2400e8fc705013b067609190943319843ea876d2222118c2208a18a3330694226923109b6431491d5179a3321ef289bc06d04e513ce05e872709e5442631e844709e2186c33f4f17804e47ea603c09f0385234e0d283cf221247c2340c2112069009601289e48b673e5c1ae8516804b00944f385b30d3227b22d9c9eb11a616cc27285350b8e1a043d685b08d031efc3f585f906b61a022d9c5b313c52b0e16385f89147228c28b4a8f867a275a469c69313e1192e0de91ed0192077c78b46458a6a16c22d9c693034a16cc322864b08a6136c3b783d905d2007c90e84a1095204d2322c1a5246e234a2d9c1a50d2616cc325914508a6140c26f84db0c8a0f3c3b782e123e2027c8559109226e06fa3b7d1791df116ce0d28693246e069434992390c5a3be400e844d08b63f1c19b8339004610f401284d9078600642d9882f087646d40de8c071586069426c811b078642843d7876f08c62a3a603d013180d234e0d288d309b148ee1e791f0a213049c04f81c09e8f27c488489e0951f2a5c5488f47151d48e60d290cf246f456c2865235870e3eb2901c41f240548ce07581c28c8746bc6d245378a6e190c2e2824b0ad548c677c8337003a008c01382b522f60d24065844d1f8d48be81083dea45b00944f3518b834a462a915d06f076148a620d83eaa06b06f40df8c7f809204d2012c025034a31fc3379034a203107c42050a78c6e429a012d1010049489e1638840a30b461428a522588aa18c275cc3c31d71488e34c8ab09d6f17e416b87be8d633adc2614025804a1ac2910c4550c5d45ae2e3916aa43f0f0c1fa5205832e3afa16bc7ad232d009633782d70d32009216bc9dd05ae4812869d0d31df948164f289e313be35d44ed4f25870610647928faca3ff13ac6bb51858f2a1f1a880c69318fd43462e3867c804b483c01291ff0ab542de8808336a037064485b4c7f8d6231fc80d50ab86ae3c5a80dc1a5203618b480784daa0370cdc15a822c9df70e0c77e4cef89be4512618c1972155308e16e82db20360472350c6a10e720e3a358cc7f05ae1ac46118c31150629c454a8ab318f22b5a618cc7f05ae1ac46118cef13c627744ed8441070630c47d683c50ee6461451f4d7588820e0c20c8c311f5a0f143b68b4f21a133be16b89de984729ec5338a39157e2a2c6118aa898f3110463c4c31870610646184c79870610641e28c3188c20fac3af877098470e0c3bfc6391e7a3eb2358cc7f05ae1ac462581970d2a487c26f877f13ca278c22092050f1e145483889ec8eff29d45308a891522308c54546b185c231fc61889e50d622a0c56f8a7115662b5c1e28383083233bc85983ea8d63278c358877f13e227ac4ee83c519dd30c616b8a75152e29845448a9115160f1427284191aea31e477d8c30a43f3a5c15b822ca43b06f40e080e501510dbe0aa836e9df7065c2cc8efa9d7f110475f51eb883a398a77dd1eb1df61572892c53d2249417626f905ca30711048c151ff8a8615048ff51758a02451263fcc7f22ea4874411920f23d6) (ReplayFast.packedGroup 6 0x4b4092860f065a00b402f883a95e73bfc19e8b0309ca2bca116c22d1efe027434e8f0111da40c42af86290c5615042a1829523022eb459690e2975b12ec3158325175a0ccc80d5031845a0a5c7bf4b4f86a61f9c26f827511962d3c81848a98b9e22a27bfc69d1efe0092116c69d0459491e060850ea47f0c5c0c1831e944f055479d90e90cf70ae412f422d9f7a08b22cac2bd0be108b67808a271efe213c11685950abe150c33d809f005a48fc259467b8c5219ec923523f8c52068c26b862b0c5212ec2448121023127f650084eb13f908b6116923f00963dfc2ca8a270472150c2ad860d07be0fd2926c473242d08b691f804b1efe289c05480c3045948fe5138f7f0abe150c147523d83da142a33dc4df0cf53dfe29f8fbd0abd165651385949c6f0f3c1fa4e3187aa4362645cf7f0629315e62b8e31076a38da513c69d247a14fc2a1923f013a028c51392491e45288e1d683dd0c4618a49088c8b086a288c30a5211a42200b2513d23f247a14fc2a186230c523c0404e8291030e0324016850b075a289a925c48b0c5d492622d81a307b2136a923c3d909a949160d18f22a06340c455d5243819649062818bcf833e135a5c6ca7317722a145c68bc518f22f3a91fc541247b0a5c2af4b4f969e13942e78aac9e4b049479250e3907600b2792c1a1023206f40be90e29077005c45f883a9abf195c063862e96132c245e78b7b17720f146af4c2f806601c24dec33d137922fe7928c2f117e378a91dc31b2473044c317522d818603041aa4b278cb20dbc1968b26a38b21740634bad89660dbc25d4b2d897604848e281bd02fa0462514c6591925289e64584b294472cb40f381a30a1528165018396818f0b8c91640c580be031c06242ff85fe18ba501ca030b9e281250ac48f090618ba33dc9f10cf62c9451485cf144d19ee1cb8a150cf62eb45115231818617c28ccc60121b13c968cc8f24a45b0b9401651fb8576097a596cfff019217c233dc67b0c762cb25f6c05717d92eb63f88795175947e633087dd14e61e548654fc783f2475a5b8cfc723d92c9e18d8b71062d2c165828b271abd475e20c851a97831a7425d4b9389d62e4a5d6c5150832291a5b8c2b503d20d52592cf2d072e1f743ca8b25162a145a593cbc116e20f145d64b25964a2c9a58ac35d0fcd2c4e5898b149cd739ac33c8e42a38b06d40878194a33309b41338c3aa283319c716913384d6382a886c65908ae0b943174ae595ca19ea58ecdbf18ce35947238e2d103e382a58cc6010ab5080629f82010ab52c3e0e181c103fe06c2100c60104012b9e5878b1c95cb19f457384e515c92c3e58c8383161d44265258a490706291a883cb5907062e3279dc6591e7543ee05183f8a1db055418a50ab8c5a0c5a7a3c4bb21da12ca793c92d09e224aa792cdfb117e3132100c201189f14fc2af4aed867a2bb257dc15921d52bce5808af915f62bcc7928b02988719342c24c25821604343174669822a3092100cc43052e14fc793820105ca1934855862e8403310c1008f27052e14fc33483230242313c08b81c0989f0c8c0908c4f0c5d3c9e621829704020cb40908ec58322070a2c2c2e5062d08066218021052e09fc8a985bd04f216b42f78ec50c4a15cc2c28e6519ca38b472e80d3080e0dac7938f4707c20802762cc43052e3b14855c117214b04340e04ec58a7e0a5c621862f0216313e08a81c08407080c7624c438a7e09fc2de8c4f04fa310c2ad4fc783c206f27ccc1bf031207027a3ce651cba38b46728e69080e034c1f28f2684030804219852309a93c9e1e492370121310e11b85c30b3615d46218f2390ba00b2100c433086e03041004c4386f6116422a8c42989f09e42f74c4394b629646218c4e9e2f04240df4f159e021a7a062c05d018a0d5418a42018402032c04b91d09e23116c26b4c4fa282313a621c2c7135626b462189ba9e1f0cb48e24ef9950210645374df3883e2cf45994da58d2616a2547cadb058e26e2325d0cf119611641ec43638b8e3c1a082c0250d3a27ac1b189ed020a192a50cc35b06a523a619e8352918b19542c748538a6a46da427c01710a521360d284da8b6b0f0c2da47df818603041ab47cd8a6a16ba282c4f10a091cd6583865c8d031a74012464b93e2310430dc35b22d514162238f0e85b70e2416d44fb89f64512273cfa7084d138e3cd8da486eb0dd41bd436386c627ba011c343068a008a1b1c69b00490d2631e84f1088e186c33d4023804a069477c8f150046032a173c349033a0cda16dc387166d0a0621680ca820b1a5c012d22d13ca27ac17391fb004a141414082e1020a278c4f889d7067a21f2082c45f08de14d417082d913c6214442689d7020a3abc31c81f90faa1f743ef87ad0f9a1e5439a85170a36137c27384e3097e16bc2e1909d06721a541b189ed058e2862140c281004a0b9c28282db23f51416325868085cf009417091fb05ce141454789e28a0b0a0417391fb004a0b6e17089df05b627c2173c0250c5a48e401286810c5a069486784db08da04a428284df23f60b9c3158627109e46644628d250d1e43ec4f48f370fba1e5428b81f91239192e25182e105d20b9c3168897034a136c8ba85030c9642ac09680c7018600b410883cf015206fa3fdc6550c5e1dde2a387fa8edf069419b46fd89e20b7a012c02513c9)) (q (ReplayFast.packedGroup 6 0x8dc63a86290a8214fc236818717ed03161fe842b07f609fc13a8c750e4a18ac0df8f991f0e0cda00bcf010d3a08b442780191102005c5018235046e121c0628ead08da0494094802d0a82156c30686012302273486481df03ca06fa4e6c4b9237e0c5424684891399121e42e884f045a005c5018235003208dc756846d024a04a48df802d05d612e42a0855b0c5e1834300848b090e0d4419289cd94ba291c4e68e671f9231924e6ce6b234a3f2433c8c5a91030cb40948ec50659005e34e8019109e220400b82e1115a15842ad82370a82217447ecead1e4a00b2456c543046a157200bc881109e09fc11680170ac2156c11b82350a823fcc13b8f9491030064427827f0d3a08b4307829b230209ec11b8559110222b417091c3097122b6427827f002e08b442780190c1e09dc7ca829b046e09fc8c0827b110201fc19685590c02183434e8ff31d5a12e447e837b109a122c88e848d20de0cd40df8d3f03e222b45828b09160e197c3ee8a73150a1e548eb48ada3f222b44e68e4519c60cf457c49cd9cd6100c4e68e2119b237fc724916301a60a8c68649cd9dfe0cf42728b02915b2d3c456833d146e139451c48fd84ea137c5d684df184e22b61cb87e7067a34bc2e78a3c910304a423681c302fa18943168ead03220c6c00bc017110122ae60488ab0b1d00667808018915717642f08290910b030c637437583b606c200cc019178108060e181bf021244e200cc22d109e0dd445682010032280c5888235046e0fec1fe860d0ab61504794802d034604840e042018d3a12cc116884f11561a74442829b046e087c8c0837504020a4451180c9056a0adc2ac88fd1662114c45689cd164643b48dc91990e4a44741bd49cd88a622b419289cd1f32121439281a323b5273657391f891fb46045c6850b139a43b4593919905ca06c2100c22d109e221414d8237043e0dd4456853f04f2080458c900e8403213c116888504f214fc455869d0536087c8c08375115a23f410090fd0ab628143068ae515e627345bd8bc516b22e047df4af39e8e18b451349cd86a22732572c725040606fa4e6c32515e647e44e68e4509ca2dba50dcb9917262eaa442c84f052622121bacc1906ea0064427822d15ca08dc11a8b13030e0fec1fe860d0ab618a431585411e5200b40d18a1a962708b4588c53f18e92b96427822d1405006634e84b3045a213c572827f0d3a0fec2ad80190c5615041ef872522b646648c08f3a95cb1834355437586ea3062511d1530522030c15b8ae486eb1a74116884f11560dd482b8a03046a08dc2ad854122a6061c148802d018649245114ae5886a18521bac84f045a22ac5018235046e1564761869d05220adc15a80c90186061c8c08435165243b4572845316223ff426a81a305d60dd40164b1188a60f6401482eb0c5e121c8828b1b14b92b9658386630fa63ad43ea83db0a162c448fc8b2515ca39ac33c916316252ca6192919906de0b940d891b909be2c945428b2d16513b0e427822d1156280c8c08235046e09e434e860121b22174761900f9c62114c0168203034604840a791f702313b0e87e8a051d863cec32c90ed02aa18b491e849c9d87198c3ea8b1106a2467c58dc725221247e2502c325233219640aa8ec30e4a4852455c69d096608b445581a51f3122ae42788ab046e08d434e8a050ab6150458d9210940b213c13f83db1156403c1168237046a09dc2ac9181140a3e5492588812441492e8c08a051f2a005c9104f959f2a0d5c0ef81bea4433fcc22a837b040606fc19a924aa01f08b419282e123324604199836e9157213c11688a9853622163078560802f005c44288a911553fce01681a124012f5622a837a963718ac31481a1143704840a78118940b0b8479d4a038536157c16585430a7e0a42500c659244127f609086e891fb080486c48a7914e307c47e8bf0909f1a7442789f093f7113c236484f9e0227bc4fe89fb004a2c6c226846d025212e40968125109e281426f90bd1fe600b42a18b23201e280a4fdc9ef0a7e08b463a89fd045a3cb43ea877d0fae14fc2af8a011f7604b44fd4a018a7e157c2ad860121b23eec1e1812d212e11b40e0862d0896065c4f18f3517aa286a4fdc7dd0f2a070c0f889fb13f2475c5004c938caa324a927c1df245a08424fec9fd13dd47e671e8e510cf239528efc50b0e4a406e0f6833693fb406c01289fd23f21582807c33d13e52c6e58d8a0093fb08b461c89fc9647031c5d949fd93e2403c80d80251646166459284df20fa00944fe8b24a01f406c8074a0394060d4a8ccc1bf1f6e070280dd057203608b461c501ba332406c29f822d0abe3eec02681c1034a27628e0c02513b13c4630983f89c1f068c7884bb388a64702462c8c523bd2dfe7ff84d896d3030421a4b0183c605724e6cb3f176627345bf8b6916020e0c1258e0e910b2204456801706a60cf444251f9843e0a3a591cb2314a1441e0f1810f02b535a60138d68a1c71dec866507587ba15042af503181f6051a80dcff307ad2e068838b7a96df2e045b78383168535d615a82909647292c5278a471aea292258dca0313fe13941cb4b118eda2c7c5918b111ef62c6a7bfc37707ad309e88e8c2690770c6c18b81e902b908b61168fbd10752eb65608a8515be2cb683a91f8907723b42af85610c5215042a1846d0252) (q (ReplayFast.packedGroup 6 0x48441148f7d039a07240e38cb11932326c946c10f03023f0a822d28d1949407e0f5815c84530ffc06f8059010e484480f8cb1039a144c3cb87630451407e3a28be908de407c0e481c71932326c9578b00a03f484402c808707fe037c36987550f2e1d1496483ff010e3e3464f904519564b8c2888081195203041d987f917d212f480f5045a23a158c2be9044a4230a7414f82a31942484465a52e38ec64b74114c4012286108a113c02b0452089c24a8ee4a58b10349628cb0a5c31594651417383ba05ca96fc0db00e54b761d98ca8a5b7158c8c052d9860e329296bd10925ab0c0465252d385da4b4688d8c9aa59f099c1358c9f17a24b369669011195d4b369638bd125974aac65252c983263292963c0e1054e09ac1db88cca58b100460a8caea5870a7c02b871e9e9b000c0068f4ca58315d465952bf8d1e2f725f2d2651959081e95f8ca703a2075464d8c9917ca081c3428724a57f1a3c2de8594a57b0e8495dc36719514ae61368c9ea56f07a480ed01d256b060c65252b38d1e16ec2ca50238802103c6578cb5209e1a3c8e7842f20454ac604092af82fe3292956c56706ce103c1d352ab83263e328c4c573231149a604b81c29663112c9344ae9867a2ba2575c33d15d5125624584810c5d124624884951e812bb65768b30a553126c3175019818e43a269ad0191a6a0f9c657501987d20f8c6564f2581b6406479252a782d60522591cb230b1200ac1d852a5803e0eb2951c0fb160d4a8620887969e4b0f8c792529f9f4e109294ec32d21d14a6e7b88b032533004c1cf52959be2382c1348c66920f4a544835297865e18ba94ac1f912bd4a4e0c991a0835b04540d6529181de3f3a947c0ff0d8e1bd40cc4ee3876e3b8a946c0ed2517064c0405289896212a4283528788962fd2942c41d0a3536ce313862b0b1935666d9816b1ab1210e31388429fe3062c09847cf8f9e3fc45f0525f8c9e151492f5283805600a4175452f813614bc14d528184f649fe01681ab24013e961e783fa9f33150c11a855e98eb028c3558b190a523e648f08f2913f6113c2c38c75025219bc2d4843b097203cc32a8fa5037d3e6635580a3112e06940df8f9924fb07847c2527b871246ea93cc0eb22990ef68d783bca4ef03ec0eb8146a4eb3f942c74ff59fea2fa2939c29f04a549c600a8252a4df1b2423847398e821ce2936c0db15cd49ae32b831ea4d30eb424e423d84fe0a1c11e4e399c720f62933c097053549962429012a4c70ddc26683dea4c30c5c18d81e92476470c0ae50c7a1ee431a80dc62f0b2e3d0480d525f8bc6163280dc2b9061609726fec41b0bfd2206440802c9bd30f4c4654c33870630ca6f2c1e7203530de32785e30b1d1d466f28751186d37966f2826b04d237a26f2cde504da37f292ec4e51201463e31b84e11e0502a602180a8a28f451c8de470f888e463a356c605105d08ce38786ad04650436084810d09ad496e21583f4a4b317648445257854a0952855c6252155233620788cca4ab033c03952538396037c36d5251856e0a4223ec61f08f940f62f6903d0bdd492e772801f1db11f063e085fea3ef00d48fb471384d61c4a910c0ff028d485e612812ea42b45ec1445211844a15dc12f51fb897a06ba786d17b1e1947e62b8862ea3ef09b403751cd806201c28dcc11302c546960f5816082cf059c652473f8e7e1b3a8d0c0ef0101264e023855b047d24364c981f91219467e497892b09d624ea8ccc0ef087526164c2895f0496264a8b1c53d0b361572884c22521ff0acc12e508381da0ab416a507da3da41a60ee81bc9603043c5805027808a04d2807c0eb04213fde1b883b09333003c00a828c922326640fc89109faf104420285149f7f10442eb4f9587a6136a7c3c10702bd3db60f481609ea3036439180729e4b0ffc2124c49887e31242314eff8c52473426d47ab8f5619fa762c41b070a3b0e2fb91a10aa539ae2e384670f9a0f8c2fb4e4987aa13526e4c7a90c8916be6e485ae9c8b0fcc87f4e218a0241f26b9c05d2402043c0164d3f89823612686c5671cb920fe14f883e99ff0a1413b802499c7076c8474cd981c23fda637c0531fad309e01980fd01ae30660cd848700e13056077805b03da032a5fbc2b301952fa6203836b073d2f9e07e81c703352f9608780ae97af075c8134bad88e2422c3dd4bab81de147421a4b998b7a2ffa321c41f0c852e4e3498328971b03640394b818cb60cb235bc63d0d6e3e5a5bdc1a519fd222e6b1888b18c92dbe1e185c096b316f41ec4b4f887e11e2596c4e509892ca6229850109392c9e315862306351fb661d856718bd1fae2398ae48f4f14cc3f587ed0fde1e6c3d386b31ae504f609e855e964b182414d4b238b1247ea58dc03917d12bce0b38af29633028c1fd480b83da202a589c0d317c92c460688bd682e3041c0b8456980aa15a2584c2a91ea121e602b8878960f01547b64b0581d241a2581c05518292bce0e4903095cf0ee401b80708e271c4c360806f000e094a572c16b17ce0edc77587b7002600148414a3d810a485a511c2b122ad281606185ec940703242f649cd91ca165a47ec157063522060638a28909f189431381188153038c05445878a82156a243c6f70d7908b62c3862e830f07b41aa40c58cae164a00cd1f111f9005e427822d0032005c0628a03046a) (ReplayFast.packedGroup 6 0x902113c06919420a941278249194e4abc7a782268fa301a465087d1193207a465382a5038a078c64d80850a3232bc0ee8c9d01be015c8408bd1076e10047be8745257a159c65a8519195e1f4464c81dd193a037c0f18c9b010a07140348ca100ae07a465382a503d632c48408bd1076e3b442f980c90ac617bc6d28cb2a1031f4464c81812101372e1d9904c8fa31464657840100d232840e287d1193a037c6e58473196207b40f38ca7193644ac15282f1010a2c1c0b2816b25172f44840c0c10101372e28c8caf0fa2327420080df15ca2f44060928b19491f4628c8caf080201a4650875303b607840ef8bd1193632c465380db08e61f425edc40d1b9632aa28cc51917a24a4c652451980d2328402b81c51966146465381df03ca07b49578c9d193632c406b808517b632ac6e59081194632a414f826b006e3d126e5c411081232d46e58cac97b7146465381e5193602140ef8c9d01ae07b465881e9193244ac9578cb300d232840e280c9081a11cc1648bed1dd6328c3608fcb17b6327a28cccb3019214649944dcb86e21fd228cc51919320774376c35f1939146665980c10a32019c0b58cb52006327228cc06919420bc465980c10dda146464e881f194618446e546ed80d2328465980c90dda3d2496a826b26514b560348ca105e232cc0e280c91fc2200c06c8c9f19462f6e1498bda9e9f3d3c03b52af83be07a464e816b193144868bd82909edf43f46564f6581ba036436acc9d0ea62f4228cc1dd03b632647b28c9a844f077c0f481e5193a3dbc64c4069a2124b6403480c119664c8c11344f5a5aa329a113d2af09ea32d464c80c10192089c65585190ac64482113c0c9044e01ae2be825e80d313d465a8c9917a2019c035806889eb08949814069993a077c65381e11962076c64d80c9044a097c12e93030ac60bb465a8f6508220aa437686d50e760364034406b89ea2f440b589c300d600d498f8c9e80d705ac035932b01ae071498e806f001645fa98ec06700a601ac0e280d726563f747a28c9b05520794653531b8182492a957c0c904ba030400e931a80d70304064931d19324c9c035932f04ba00749578f5ea65f4c749085327a63a326406080c902ca4cbc5e88f5f003a4b6412e531da64e4c745e8932f00d54c9e06080c904ba007499381651ebe2f44997c06709eb13d465a53278192097400e80c1263601aa98ed31d0ac6030465985770afa32d46558519264705940404519881e32a41768753193a03249938caf0a32329c99180dd26533f346515327881e0d9c06f83b326460e84653874703ca07b4775912b17ae32c2992cca5193e011c98a531d818203248905313881e32d2035d18119662f442b185770afa32d4655840f00d632640ee8c9d01ae4c72035ccb30aee32d42be8cab081e2f44992806b196207b40f09312a64b32cc5e880c10192097410e8c9f04da328c65282d50b3a0c92989d327193901ae6558473196a158c0e282ed02921bbc3a59333074e01ac0078013160e0aa496b8ca6a6070324938d30304bd2f96776814889eb4c94659406789ea019c64e44f599660594064816b1932329427a8ca1060e098c989825d0af6120c7a044f582ca270c659816b1932329433a93291956035c0e2805303d2329c15481e31936021405e87270db21cec7be87110e8a07ac658867917ca3efc2d6927108de13d2938cbdf074e01b493844f59962326c0e284b9096e14443ff84f5098232b44fd83dea653123477284b71ef30dcc2364be58ac6159c7bc8caa80cf270c6598053019207740ed81e103be326464d8cb1194e019c650932f17ca036406d932919452f961548679010a071436d87d10e6611bc23985d5161332ac2b183ae9387103c208840b19562f9465840699612328a033c16b193a077c65381e1196219e402a80c101924cc406c806919460b5434a806713854cce23983a4a663077c65382a903c232c433c841103b6326c04281c50db61ccc99792db0ba94cbe06080c90be63b5c65185f5200232ba996c2d519454c9e993932b85da4422994cfcd195d4c9e6598bd101ae329c9928cb5264632ac2be9180a64b15dc8c05323838a0aa4207932308e632c40f38c9b2256021458353239606304c990c00f25b60e9a98fccb317a2035c06491e922e632ac2b18577196a103c98eccfb19513dbe7b78c9a8dab03fc04281c501921b5298dd2c91ebd4c660f48162a62f0a8465180f51fc94c560c98f5ea6270974013815e9fa703c47e943c987fe0da41e44c15857617aa28cc2b901de1d4c64e81c91db23054654801d19620d9c12f84730ac614640a45311831e020295dd2bb074d00460ea805505e21bac7be8f890e22004412b46eb801600343754c358bea30d2987ccb5081e1044655930d890a32c291cc11124714c2e07a8caf07fe10042018cad195632c41b89309892e3b92983c16502d6056c64c5305a5aa3aac981c57719653b462018ed0a60307b434785bd205d4bfe32b830b0b0618ba97ec01104a54bee8228ca2a5f315f41d652f78ac617bc97ac60519654bce02d92f181da032a977c3b70a3a32ba976c1cb05421e5a7f6c29f1fda328a975c68f0a3a1432974d06f1dc94b9e20083ff080a32ac6568cb525823fda972cca5060e3282971c037195148466528307193108a696e80df00b20ffc04390451946)))) (q (q (ReplayFast.packedGroup 6 0x1d6419c802706d6204c03385ad079a12f476886890932143a7f2c23d021e326c01481130afe1bec07c8cb109ea16f46d2c4d707bd176e2ed8cb1081a10246558cad0762369495445db80ce3f646558401195e176c2038cac8bb73f94217843107b2473c2ed862f093214327ecc497076115fe11e8fbf021e326c0e884871942015c042811302220f2c01480bd1fb232c481d840107fe32ac65684970afe3fda81dc02100ce032c65782f902f23fb664e835f19453f962f585ef0b721a243174fd9881a32ac2bf83ac9f7f00840338308847b0084033823d06130334065423d996a043c64d81d1090e328402b808507963f647f68f7d0e8a08f4237848d19564ab4654423d821e326c04283cb03a2121c65080571fda1b6439d8029047a32c41848567076232aa184c67907963efc2d68fe4847b3fb401483b11956329411e8183234908f62438ca10ace015c0878c9b010a0f2c0e886d91e920ce408981110036009c176830904ae3ba43178217259e47d464f8ca30a7e08f48a94fed8222043c208840f081632c46558cad1dee3fda7ecccb5090e328402b810f00523f6432a864f1fca3fb42078ee519553fb62d68563196a326c0e8808507961b6405e873b0df6175c33c8cb103a203e403390530a1d3f9608783390222009c4094fd9821e0ce40898111004e18bc2a288129f97044408780290822103c6588cab1dee3b92409c3370521121e96c84868b17160c2c5862e8fd715c46594581804e097a243c02704b90f2e1e5829d004e121c12e44f597c232b2243c3cb090e32d415484f4890f0f2c14e802724e108b62c0822c879702b414e80f90052006c010802700ce328415382a5053e32d46538ca3055e032c9798c9d17a21fac8f8833319360f2c14588131fce327c89185eb196216ec089845b19320f7c0b58cad1f96121c5f045bba31232ca1e5cca1054a329c3f583330052008400d91f1054e32d401380670b760f2c6588a2908ae325c24c811894531a3c980845b0a1d0f2e65082a7196a16f465685ad054a329c3f58333193600847ec8caf017603e42608be10dfe1d648a183ca8fd7328414f8ca300ce0a749798bd1054a329c01082af193a3f6465782a7196a02ec0568029004e0a442dd834f21920b94514868f1e9e178c6588113076232643f58caa9fb3019c7f64f4f8d163b462dd862e97270c0c14e8b930db936962dc91669a6b073476845a38b4632ca341c2e30d0615223dcc405081e32bc3dc8caa982732746518ca5060214625fbc1d500aa089c35d87410016004c3cb82a505423284651904517a246042b185890f6232aa591c1d500aa089c0b58bf70d761afc3a086e5254e0514237800b00262d3465a8b2319564b6c3d84bf7844e093a5c6c1d500aa089c0018009000a00d40a28c9f0dde3dcc8be874b0ac61ec46558589196a2d3620282a91ef92cce1358b8c907b089c2098cad1a6a0ffc2114069844e015c3a98c9d0ac632cc33a85a9195217cc03483b3196220f47684b03857a016c03392f090f30ac406547d184ce404464f46d182fa3e12034c06700d2328c0768fe50c0a32842b38cb480d301a415f85630ea632741148cad00b608bc36887d1196a159c8c08ca08fa3030c2de923124c61a248bd829b05151b461208ca10ace32d4827851986be329a120c06717ed054e581839e80d34b2c64f4067838a01a46508519195e1f44655822700ce2f443a98c9d02a632c40f581ed03ce32646538c9b22560a94178808504822c1c20283ff196a32b4368837121fa404c2ec850307bd09060a98cb100ce2f443e88cab018205947af801f2055054e0338bd10a3232bc11387d1195601a465081c50182100c1208165229a3d7c64f801f075a158c0a982f325c109060338bd1018209049588c9884831464657840300ce2f443a98c9d044e1f446558069194221e40f28ca7054a0bc41208563075e43f42378cad010e304a43cc06717a201a46508879053e4bea43ccc9b0a3232bc201806717a2089c3e88cab018228f42378ee5194a007c98a406780ce14646578831877232a236ac7f51965019e28c8caf00ce0ffc656840319621f449328caa80cf019c5e892c900ce4a2a368c0c101920d7c996424180d2328428c8caf044e0a943e88cab002211bc98d41538a3232bc11387d1195601a46508087010a02cc6568c9b06e2078c0f28c99194e00442378ee480cf090464e8519195e089c0348ca100ce0214001800b1936078c0f28c99194e05ac418907280cf32cc1208c9d0a3232bc11387d1195601a46508067196a15d46548153054a0a7c6538ca303da4abc3568cb115ce34d4289903a82a71f446558067196a15d428c8caf044e054c0348ca1038a1b441358ca3194a18147b540678a3232bc11380691942015c0e28067054e0fde7be86bf049f2b9c6544249891a3262120c519195e089c0a98069194207143a981dd03b6077c5e88c99193644ac6538085054a0bc43688b0704d6019c6518cb3169a32d2113c0db01be1b520a9c563044e2f443a98c9d0fa232ac28c8caf00d2328406083ad075e43f400f837308de32b41fb8f5f010e450c0b28153193221e465381e503da326c26e8cb109822cca113c5630fa232ac28c8caf00d2328402b81c5044e0eb487e8365195a32a40439143006e3df47ec873d0be60e3c6528cb30aa2) (ReplayFast.packedGroup 6 0x19c20080cb195e03bc17c8bd1103e327210cc3cd00a3089c650807d1932014410c8ca31eca09941788309856a329a10cc2ab00a300840338309029632ac20782271942159c03e8c99039e021402a83cb0db21b6c7a4874b04ca086465192cf093601445e88015000e0e9c0a18f44843301f464c8227194209941788ca7029632ac20781cf0796021402a86db0e961b6439d86d30dee08642b380f90052019c1ab86770baa175c0cd85f30b5a12f440b8bd11a9232bc1ef8fdb195909960a58cab081e01f464c81cf0796021402a86db0e961b647a482271942159c07c8b071dd2095c9678015042e328c1d08c9f00da3b6c5e84219829632ac20782271942159c03e81971932073c0428055079603e417682e5023210f47df86d90db62c1c7c48ee91e921d2c23b92cf04ae005410b821907421c6489b4227804e089c1328f650ada328a132c22704ca160415c8313194d16061138580947b14742844265829632ac010802700ce103c2008cb5195e0aec84781791826099243cc68f248d089e6598879044e3d946578ca3055a3f3243cccb30aee32d40a58cab081e15be03e8c99010a073c07c83cb00aa3d6a189c07d193202140e780f90796015436986f720a1052e43c8ca100fa32640a582f1194e0ad465983130af215bc0a582ed0052006c010802700ce3b9464b834e90f30c4c3f1c57d19651c9e0b2807e8e270bc42f8c8f1194d176e8978ca68b2b17cc2fa90391969104601b82271e4a109465683e123b108a6228846c8297006c2ca8caf02963b245e8414b8452328c2ca8caf00523b9422b846f075a01f464c80f900ce121465881d702963bac20885bb82ca05ac7c28c9c88233d942b1807d19320f2c3898ca10b16162408a8cb51936104451e42298b2a32bc0148ee50042019c11480f510f24c3a2cac0291dca4c341138029075a158c772845708de01f464c83cb01f2075c2018f89010a1bac64d8ca1022a162a24cc49900e515ee1358b330933001c1284229855601f464c83cb01f200a4010806701964bcc06680f117a232740b581c9160e021464d8115022e1f94659407d845201f41e6c2b719690c4e01483ac80fb08a403e814f8556328a03ec07d1942009c08881131966329418382610af647e203ec2290186006c0a7826b259e2f4403e8caa829f3d941898229021e326c0428029079a32c4208814f17a2126c65584991eca030c179932489373d942b382f3259a327a0a7c31300ae043c64d808507963df43a286d91e92019c0a78cab0ace01447748015000e0bb41d38f4508de05940b0414f80ce053c243c48d2091053e014814f1dc90f3601483cd081e4c2465543cd9eca0c4c0878c9b010a0f2c0148067261232ac2b38ee905da4072189c2290186043c64d811302220f2c01480210156074c0e381d119623274653904f0ea60abc15c8cb517a2328c650826b062632ac46692c725de32bc21d860d19650c4e24b8cb3047b3b9c1d84229821e326c014823d195608a40e99309196108a6010806701960f3464e82f9062632d47e98ca30bea101411480cd090e32840878c9b010a4b0a1e6c313196a3f2c0878c9b038e0f3224cc56307590f362438ca100ae043c64d80850796008403380cb019a02f437d823d19560f346568113022203e4014819b097a0f7c2df862f093632cc2bc83b0847b0f346568313196a08a401080670196033411e8ca7090e328402b810f1936021408983cb01f200a42b3840f093232740e380bd0db217c484d828d0df61cec6588da5002a16b41d385d709e2066a1e6c313196a08a401080670196033411e8ca7090e328402b810f193602141e580f908160f346558567093232740e380bd0be21bec5f08cb0893303343a982f925ba23345e843cd80523b941e68677062632d4205802100ce032c06684871942015c0878c9b010a04441e5846f1dee32c40e984c1017a1c9c27c43cd862632d4205802100ce032c06684871942015c0878c9b010a04441e580f9079a32ac2ca8ef7093232c22cac313196a102c1e1802100ce032c06684871942043c64d8113079603e42ed902f19610f361898cb5090e32842b387e28627044c08885951da20f34033823d194e0c4c1ab4595879a08f46538113022216ec2ca47e38452008403380cb019a08f465384871942043c64d83cb01f2101c2ed8cb10be2071c64e875305f24b743518bd08be3021477482ed256d176e02b808509310f3601080670196033411e8ca7090e328402b810f193602140898111079603e4014868b0d1e18bc65881d30bb632b420483cc8453044c0888029196608a43f28caa8453008403380cb019a08f465384871942015c0878c9b010a0f2c07c8029045232d42b392cf081e328c97982af01ea2f4464e8caf038e329405e86d90fc60c0c37d873b195a1f7c0cd8677097a175c2d683de8453121c6508cb30042019c065823d194e044c08891891e9e17bc2f886050c0616f46518caf195a09ac5e88753045232727a7c1110226462401480270d163d3c317828b0bd6153c16685590535176e2dc8da48aff0c0c652449983a60f3605e86fb17c108f611e8113022216ec2bf86fb047a043c64d81d101f200a41e68cad0b7a414c1ef43cd805208f47f28fd919563efc0878c9b010a0f2c0e884871942015c08881130042019c06585db0db6)) (q (ReplayFast.packedGroup 6 0x32ca032c06700ca0ac40bc406980be01a46504065993a328c28c8c9d17a201a4650806700a21a3c28e850d00ca1c94656840719561624248825e80cb019c8958065193501a63da881f05da17c2032c68f01721434416846f097a3f143db405185760af4650881f194d0086014814b1956014464d8115022e0084207840d080e100465a8cb1195a32bc26883df0b7218bc344851d0e4900860288c9b00fa32641e580f90042019c10c8cb100ca01a40a78cb5044e032c09f8caf05f23fe40778c9d19462f440b586c2827f04fc0b38c9c827f083c034814f196a089c10c8cb11f7e01941328ca1029632ac03e8c9900aa0f2c010875314464b745e88ca32052081c3a4874b1e921b142bd813f00ed081e0a58cab04ca328496e8021029e32d410c8cb11446328c107875317a220fc2b1807d19320f2c02a806500d23efc113902900ce032c5f482071959083e0a78cb504ca328410c8cb10042059c64e875314462f441358ca282cf01a40a78cb5044e3efc032814b195601f464c83cb01f2006c0e48ae5055a3dc20a7c219196201a47df806500a2326c0a58cab00fa32640108067029e328c7fc8caf02ce327457292f317a1059e0348219196200840b3814f829632ac1328ca10ace086465880691f7e019403e8c99079600849678119039232743a9909117a24b1c657406980ca0994650814b195601f464c83cb00d20adc65a856700220c22034cf65029d01960328f65029e3efa032c14b195601f464c846f04ca328410c8cb100a2326c01080650392075464e8ca70ea64afc5e88cb500d2424465792c702cf455c65140698a42030c77081a3041d019603282ed048e329c02892d080cb091c653814b195601f464c846f04ca328410c8cb100aa0f2c07c802100ce09541598cb5044e4bac95f868f209e1b4c5838257195e327497b839d02ce03dc0328068848f052c655807d193211bc1328ca100aa0f2c07c82f104aa0acc65a82271efa1b4c58386bf0e22059412b839b073a019440184990626327a032c16504ca328403e8c9900aa03e400d82470d4a019414c425780fa32641e580f9160e059402a8f7d0e221d141328ca1029632ac7748257002a085c1d08c9f00da0c4e7c68bd0856709541328ca1043232c40288c9b029632ac03e8c9900aa0f2c07c80210ace0acc7be8b071dd21d143888165259e095c6518015042e3fe41d08c9f195e0edc77a8bd08567052c65582651942159c2e182191962014464d80290042019c0438871195a13441ef80cb248e16fc72b425584ca328410c8cb100a2326c0a58cab0052019c12a8087195a0adc26883df196a143c2df85671cae21c212ac2ab19460994650807d193201541e58f7d0e220f340a58cab0796159c967825484cb0acc13242ad82ca0a6603f8bd084cb014464d81170052006c010802704ba097c3f58d5e8433052c65580f900fa32641328bd70dde1d2c10c8ca103ae11cc1e5829926423e2214ccf6519460ab47df426584323284176802721fd086603e8c9904320bc414c8ca684330864651814b1956099465a8567055601f464c81d708e60f2c07c8fbf0dd63e2214cc05125a5099610c8ca300fa32640eb814b195611cc0288c9b079603e403382b11f7e089c7b88f8904ca059417682f1193a329c078834f03420822113c051193600a40138087044e32b2132c21919460ac47df807d1932075c0a58cab08e60f2c07c8f711f1205ac1788bd11606329a10cc07d1932075c0a58cab08e60f2c07c801b1eca08645e88753193a0a6465a82650e4e3dc2132c027010e32b413282f38b7a494214ccf6500fa32640eb814b195611cc1e58567259e0462132c05119360ccc28c42199eca01f464c81d7029632ac239805119360f2c014802704d604642b38cb5196608640438cad056e089e2de829103560f7a10cc07d19320f2c0eb8ca5029632ac23980f91ee23e240b282ed1f3d046684d8999074d01460a58cab00fa326402a83cb010a073c1898ca305323d942b18051196211cc20686db0e964aea028c265194e0c4c010829900a232d4113807d032e213c0a58cab0d1e04642038401195a32bc81185930c062e6208cc051196a0994653868f0626328c10c802100ce3d94065807d1932073c042819700aa0f2c07c802900361b4c37b82f305da0d648f8819b023212f422b924685e702141138ca100fa32640e7831319463d9414c856305e6327c1e58ca51dd209ac9558bd084cb0c4c1328ca28627014465a8227194201f464c81cf010a052c65583cb01f2008403382b11f7e032c97980f101ea2f4464e8caf02d610049268b0719620bb43894299829632ac03e8c9900ce065c4278051196a328c10c829905da089c65082f1194e11dc65884730042032c7b281cf0796021402a83130db61e1c36986f701f200a424d867709f212f42608cad0b7a0f7a24dd2310b7a13d223bc021019600a400d80270d1e479c9598359192e28a2189c07d1932089c650829905e2329c10c8051196a052c655802100ce103420380cb196232b42de91e68533328c10c82271942052c655807d193200840338265194e0a6420092c501960be45e887b519390a666518265194e3d940288cb500fa32640e78085029632ac1e580f900ce3e242378473053232c2132c2191eca089c650856f029632ac03e8c990042) (q (ReplayFast.packedGroup 6 0x81c08c86bb1ec2083c4468ca0841f0bc412842078022030c1238bd104d609746504119802203341238bd10042019c124806f05f20aea030c01500123264653824717a209b402f8ca105e220e202fd109002b329c00a8ca11952017c005800305da002464c81d5002203341238bd100c2328c07a80f1195e32741dc816b22fe01c2030c05f010a326c0438cad0022018417c86ec80c301843a08cb3044a0044061918100d60462030c24717a20ee43b18cb3230232942bb85710cae0bf465a862f19b2134c1f08f7e80bf002464c81d500220334061824717a2014c3cb8f7d0d761d14030805f194632a4124826d1966327c8f49173023332ac2b1825480c3004465782f901ea3fb202fc011048e2f440788312802b0bb40048c99194e075400880cd048e2f4402980151fc209ac65180f5195e01761fb8051802203d46578009193203341238bd1001605147758ca90d822b9a00ac2ed0012326465381d5002203341238bd102d6327417c80f1194609ac654803704920ee463786bb001a3d841284009802203341238bd100a60084033805108de002407a80f1195e327402f874100ba0054983820f194a3284181848d194e32ac0e582a5076e211a02ec0112616002200ac0611942091c5e88015194a09a464f8cb30022002407a8caf019a32a457386c50ed6017200ac0611942014408c815505da017c7b0872f002200240788c9d01ea32bc066824717a2014c00a88090d7e15fc65381cb24ae0a945a683410ac61e5c65a867724620ffc2de8cac829f144c27b411980120144008824717a2053c65082070caa04620a7c05104ae017c3a08011001203d4657805108de091c5e883b708022f7c5f483a5196a32b42b186ad1965046602f87410022002407a8caf00a211bc061824717a2081c2b191e3092632ac985913c80bf00440048051048e2f4402f8ca1040e19542418f411f424b9402fc7630d76091c5e8801504d232cc64f8ca500bb004400480f1193a03d46578051019a091c5e8802100ce12342448675029e32ac6588559076e100428984230fb232a41f085f3107a168c1bc854507b10056008800901e2327407a8caf00a211bc066824717a212342448cab19620edc20081cd00ee017c0b282a5194a2e4c653400980a2095c651806119420a7c1238bd104d6014423780090d761d047b0805d02320864129801507450466028846f00121aec3a0805d19460184650829f048e2f44008826b1ec2008465780f708020e7c00a825105da4034652405d80121aec651806119420a7c028846f048e2f441db8caf0432122402e8cb0801300840338009256a056a004cca300c23284028846f05da099414f824717a209ac008840d00be073464e82f925ba0c242bd800920da1c5a02fc011019a091c5e880530232086465783b700bd01860108067256a4b640ad405fa052000c184405d881a1d0400880cd048e2f4402983a5074e0edc00782f9044e1e5a028c02100ce0902008c05d1956091c5e882ff00be3284135805106b232640ea8ca700c2075c658904f196a004465785f5053e3d943918011195e091c5e882ff00be3284135828d849232a2028c011195e014402e8cab05fe017c650829f048e2f441358f65195200dc1dc8c6f1e9a021c2b18f6e849300dc1dc92de80230174655806100ce0044897824880230044656808700ba32ac030806705660a342ed42b385fe017c650829f1eca00446568087048e2f44029805100ba32ac13580670ac60ebc6548037091a3d142dd8c98851b014417f805f19420a7c1238bd104d63d94029802100ce0a34774800705da0bc47a282b319310926653806703aa07640e58c991962327424b8edd0a4a424a008c05d195643f42b1805f00ba32ac17f834f194e0144650829f1eca404c237801104910d3e02e8cab00c2019c897405186b2326402e8cab00c20bfc1238bd100ce270c65a839d1962100c2048caf195a032c87e80510bc20d3a1cec9c3196a0174655848525820eba1acc05d1956008403392b5091a0572120d2b502b908662b3813e80bb091c5e8821900ba32bc17f805f19420a7c1238bd104d63d94466813f827e32d202ec2ff00be328414f824717a209ac7b28067258e0edc2008cb50d46158c65982b70196017464c82410fee014c3cb8f7d18de40a435d8711000e01dc0a182508483075465381d71962180481c405f80be090217fc2ff19450d3e8008c9c8627060c64e4309876e4b7a17fccb30556418a15dd30719390ace0b2815a855b3d0412f4247848e32ca14cd2a51db109962448cb084af1234655425588020ecc80b4247a5923ea46524227839a3272107c16b2421081e42a80f1193a03d46578183994a0bb4183830119322c8c6534167996615d465a414f830605740ad8483091e0bfa09fc14f01de2f4409f8ca3196632940a58167194209ac14f8f65040e158c2ba8cab041e1a8c10cc3b51951083e0108bdb196201948328c98840f32cc3018f6b1949059e06185771826098a0a7c06702ce04fc651829f1966053c652814b193a3d94301802100ce19d421d85a90a3a158c2ba8cb119562f6c0e6811908de11cc64c818302b9053e033814f194209ac3e88bd082cf32840a7c2bb238d052e0799002827f32cc1588fcc80fb05f40ae4069839a4592032cc9d17a201940348ca31a1e) (ReplayFast.packedGroup 6 0x24d42dc85f30ba62a822edc33921ba0b8452b45d3851a2aec56c887310ee3cb41cb87e70fba0aa419c8d2f0f2a295c28b85151fae0b84929836f0e664b6c2e945d78b721a641468abb03f23e6c56b45b98b722b142eb8ad715aa0a3473d8aba8adb0a3455d859b136a29b456682c7083e35dc2e5856c8baf2b5456c8dd3159a35dc3f88795051a2aec7998a6c8b77096c2f645b995422b542dc8a910b7629b20f9c1f31ddd16ee1468abb0e5a128456b45b9851a2aec56a920314d9168e2e587a71aed165610281bc8b030c642bfce8b066d15ee3298c4b05c20d1c746456fa0260fd2146c69d15aa146434e856f14fe1a6c56b8ad5051a29b22b7c69d15aa26d4163869b15ae1a5c56c86330cbe1f6c35985ff082625f435589ea8adb3c142fd45538d6614642ff4525a44e26d228cc2c7136908ce6ac8c5a8077099c10b803b046513fe645815a89f3178c84444e38b8e138c8dd44f7856e17ba27ad1790bed126e2958fb4893314f45fa449781e20842248c31906360ae415644779b4235340b58c3a882300f41c6873f0119102e2448b0087ef04b48ed4167857a07b43478167037d0f362008ae4879707240fe43a782da309a02fcc4f235a087c025829700bd0e8e534839d94be0e2453043598b8e19121a7c40922750c4e0df804903790c0e026804b03810bfe08481ae85f304240ed81ae85e30394053c049014d0aee27288a2856737cc59e8b66854f286c5e2428d88362102134c4ff179d09966268e290772388a12bc03d01a244d40cd425386662032128c2511b3e37e42898df684a3094412982691b52144c70f42539856144c64a4251908a3872127d2591de647f2123c65f058e3eaa0a8c15105c23502120c3890aa5089e2a383a90b19089620d872a843300a400f812e840f2e442758ba883b3079c0d841838c4a18b418c414983b6082a09fc5331d8504662428f2e81ef1a5400b406585c2019205dc4470df902e62e3919c80ef0f0c58c4067802e1a7a032d0cf00c33794286405f814a030c0748f090515017604f83fa804318ac3118316802b100c0ec879680230af48ac400d82ca04cc453400981be4182003c00705da01748848ca0800f091c00680070022002465180f7054604fa004c061194e01746508015001232641238bd1001a32740b58011019a0084112805f19363f7401780350ffa327a030c01101ea32bc02e8ca1002a002464c824717a2003464e816b000e02ec05b80cd05522e3465a806f0d762fdc608405fa2be49a488c405d994a002464c824717a2003464e816b0022033402e8c9f006a001c1528ca7002a00846598fd505da3f7464d81c322bd0176003829f19460a9c65a829325ea0b4200ac007048e2f4400a8ca1053e0a9c1348ca3196a32cc64f860500a30a4c1684015801a3274003824717a2019c96b8ca7262e32bc0c19108801b001c00880f119460a8465382a3196a0a7c9828ca0800f004400380511956003400a82f925ce100c986400d80be328c1238bd104d600346504015800e091c02f801101ee00546568c9d00a232ac0048c9917a20184650805d0d761b947b0901321fa11bc2b192fd0f6d00560048c99048e102c204801480bb017408c406180ba001c0288cab0fc63aaa006c05f1946001c1238bd1001a4ae202fc00700a232ac00880c300ce03d43dc8caf196a0ffc65683710da9017600382ed00ba328402f840319620144655848525cd017e0048c990022091c5e88caf05f203d464e87b5194501761768051195602e40048c99002203341238bd1001a327c02e8caf05f203d464e8ca302d647dc35d86e5029211bc7f78cb280bb01446558403080a32c465a8589223901460048c990022091c200840f081a32bc17c8015996a0194658400d843a0044061825f196647a42bb93131955001e00a800725ae3282003c05100123264008824717a2001c0b58c9d05f2003435d828c801b00541238bd1001232640288011019a014c7b0800d0f2e073c0eb8c9b19620ccc343922c801b02140068c9b0d6a0942003c05f1946014400a800919320044061824717a2019c0308007039e075c0e48c9b1962327417c805d0d8a1dac03b8cab258e32d4347816786660d5203bc011001232640e48c9d05f2075c65881cf1936014400a824717a201dc65484110bea059c2ca40778022002464c81c9193a0be4123883117a1017600880091932072464e805d05f1001e02f8ca300a2002464c8011019a091c5e880530f2e3df47a28bed0d761c44003846f00ee094c1cd8b0880c3002464c8011019a091c5e880850162326c35a871480bf014400a800919320044066824717a203c464e81c90e2a0bb402f808525a1017e0048c99002203c464e81c9019a091c5e8805325c63d12028c0150012326400880cd048e2f44029826b194603d40788caf193a05ac0e480510f2e1aec02f40518012326400880f1193a07241238bd102d60214969805080bf004402ec0cd048e093c5e840158012326400880cd048e2f440298ca703aa005465180f501e232bc64e816b00be3284178805c802b00541238bd100c209b41358207193e08746504061802203341238bd100a6002464c8ca703aa01843cb86bb002a046608c8ca8841f030c12e4119848e2f4401b811880c300546538009193200440618003001a018464f821f1952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x211c20088190ae2195c0b282ed0106143c0c581930e72340407d8b07039e07540eb8d7f1b863734129c25320351ce620081c9160e03ec68d45f1808e062c0b282ed047e154439c8007199233542f887ba8e73100404187391b5e344c0e492a2908f011c76c80c322e6158c0778edb11da211c3e788c51972355c2878d52918b011c76c80c322e6087442387cf0ac603bc476823f0aa223146bd8cbd1ae21ce61f4803d07660d9c12a8739071d23160238ed91f1a064c3e780ef1ac2211c0238ed9018645cc7c6821d047e3c040c987cf0bea29bc1d98d5a908f3e343e781931ab91f3e0c08f8c80b7011c7c6821d041e0bb476d87c711da016c42381810f9d211e42382a319e2376c846818b1a65211e6d88cd7031623123e7cd790546355202dc0b7008e3b6406191731f1a0874107856302ca0bb407787c711da2a8402d813b0f9e062c68380fb1ba217c40a247cf91da3e343e380471db203bc10e820f05da04ec06191730ac6062c17687cf211a1eec67585f18be21bba3e7c0071a52143e42382548277378467b818b211a34e202dcaa1008e3e3410e820f05da3b6c3e388ed155e011c76c821d00b6030c8b98f8d041e20642b8865720360c2c44089931ece0a8c550813b0ac6059417680ef01823b6c3e388ed0316070c1fe8eb11efe28a41a3850f157603ec3e74abb9a2e344c68c83b315212abe15182a919a636b4846818b1a212a867c680b715420aa41518181008e3b64061917300b63e3410e820f103215c432b81651db61f1c4768d511a8a32e40c5830b203608fc67c88811d5a166c01c84b30a222fba550cf8d0302064c6b34a9183ae11cc5f2872082a74a6c007815294ff07240ea8dc694db020c0438cc2899b13347bf4a579d020fa46784a298b8230224f5c40f0749175620282a30bea17524e1cbc9175e2e1c75f8b728e5f18dc39749b587fe0f942118fa701192666756846c9103280444049938c5e24d622d845900592336023823f0a7a264a462d08d1a291f3e6a78e251b0e389c3e78e2a9033087440c823e914710142fa8428904320842af488d92c621ce13f896a90ab194c317484f909e071c0e78d42909f35f469d4299a5f215f401582990186097a423d095206d0cc60428fde835b079419881ac908b030421d483f958213c454d483da1322ef241cc4e509c22cea41acf3721523a7a418c2752179207e0e681d71a95083e1078ed8902f39c46868e0a901f101461a406f8066035c0b6806e901b03d421d48098e263fac5f448038c4e18ac2c747fd814647823fbc533236d1fae1e990888fc74ba42cb46e985ca1ba233fc63b09ca19fa3e8c41d0bfd1f1e0758f76818f031c016854d23851ed606a87b4857b0af41aa41378052007c09b47b9818e19647b190188f6b0f941ff8eee8f4f18ac2484793891241ec882479195d22caa3c7c6270c5a4482399c111263111e622384f108f11cbe31c863315fd1cae3f3835d1f351c9e2788ac08e47286c5dc412b824604ac016468f838e1a3a1d3c1c7074d1c8620693328e33072495347178c7a332a38ac40519b11c4e203916887930f8c1e447118802372a169c29505a5089e32a82268dfb162460a46ed83163f3a368c1dd0da101f60ee807c8dd7151461b46db819e473236cc03124a90bc60dc82f085f306cc17c4569876615a236ac2e524751b0e1b88ce88a0b18f428246b5a2ea456a2a4c2e30a911ab674a90308d4b43f480984810b161f9446246a389a24752350c04d1e551a3e06881fc8bfb073c91045fb856e16f485845db81a61c8404545d38c4a20d22dcc80f1cb115b609681250eed154e1c490c6851b432c3c787910f361f5c7ba91b682a3146456a869502a22b5c1468abb15b216e42e98ad90aa60a3455d851702a2311456b455394da15b45488553158a05446168ad68adb146456a869502a22b5c1468abb03f224d42518aa115b213ac58a455392fa146456a815101ed14961b08c5c8a33054456b8525051a35b455d43bd857e104c2ff415182a21a6456a41518d26295c4be828d15762b642a98a9114da107c2b68aaf034a0ef453f8eff0706434c550914508a6137c0a8907f0bf50ef61468abb083e25f44f580a30a3206fc56281f1077915b61468abb09ca480c28c8ac48aa70a3455d8d6d15b215b41468abb0aa614522b6ca5712fa0a3455d84df09ca225c55745538aa61e4a28cc69315b21a6456a828d1576107c6e98acd0bd2172c31d86730a322a8427581510ada3a8a28cc69915aa1a4c56c85cb0bb614642fe45db95b20a3455d87bd0f8e3ad43ca915d0a3634bc0fc85db12691a2627592128a7714cc29d86a08c0b137c7cd45fb8c7e28fa2e9c4eb09ca2a84557897d228a295a2dcc4df15b218cc0a8c28d0b7211bc2838a6d02a22b546f3828d157611bc56c8eb30d721f743bc8a9112fa11342e9415194da16e41468abb02a217ec3968ad68bf70a3449a846f0a1a29b41468abb083e17cc06081e1087617ec6ef86751b7517ee14681f9157505460a88a6c8be31d2c12a41518be22b5414685b915762b643968ad702a21fc43bc84af1521054656a846f15b20a3455d91ff1f2e295c5668d2f0c920c840a8850c8be30a342dc846f0a0e1a644be8a6d051a2aec56b8eb30fba2b6423787791522175e2268d308ba7295c0328d2e8b7316e434c8ad70bae) (ReplayFast.packedGroup 6 0x2c360d484da834f00a400d8b0d04ee069c0654b2f84ea1362575caeb165d2e5e31c8c1a840f081c2728b9697ef2fdc2298e0f1d0932760268f22993746c486d84df178925960128964831b06342364c998cb6005c4b14a0b941625b264bc107203d324608983189917012c02681c2990f080c0e14c6f895a34c262ec2e10175309e311862b0c521244083815d019207a46134a05940a10ea622c53f221930de595855a986b3ef40e04c278a86097c01042bd83ca0af20fac58703ea156c2a1812a983b10bc0654c1589be13948a28aaa982724d426e4c1183060ab224ec44b093920f641e8ba697ef114c9204bf5818214325f6c44d0c5d2f965728b3482ff0c5c0bf831e832306440be831a86870d0c1a280ca97c318b4187849c845b43a4241822c97bf141c28681e709b52f6e32d84b895430b845504bd78cb612ea5e8c6290b0612725e7c157025d2f26314849301892f161e190bc977307b4065457f8afe0c7a550caa1066d2bc61708af1066d2bd61708c4b068e2bc6580831e95df1b5441d4a19a38a18ba505ca2f0fa63ad420788f314ca139453348cb88aa1fea293c4e5112e282a28cc527112d09364fa824d0a32291a207c7d31d6a1f543d681a511e6137c86788cb0c5a0f0c3b790b72142077c189840f02a114665378f2d0fa63ad419e86392206276c13f851893eb2704539424d95e227045238af50c6627d45778a1904992bbe2e3827f15dd2ebe05181be8d6f050c35b4ba982361322566cacd21112e4e8bd828e97230b840f383368fcb41bc3f249c18d2a27023ccc7990f1619125c6c44b0ff527064e0896c8c9f193c3bb862e970f178c37c8ee524bd2dee32785e30d212a465488b6796ce0f941f18cda96cf39341f48cde9523338473083e71c9d0dd61ba81c093831a4c4ed8a6f1382291c54886970252128c5b380a321e207040cb8a7114ce298c8538a6496cf29c434b86630fb61acc5b34b73a31609fc46b4b6794ce41c45a6c5250bfd2a464ed8a9114dd0ef61de86aa9523291c534869714e2249453381f90cc61f543ee879b0f2a4a1452f8a91168f09fc0a844f987a613e2587c0a3161d2d16580907c9683441c83e47e38c5218b43f1485d83ca410a207c85d081d266642e899891832174460499390ba264a49ac85d1269220642e8880818f217406346a190ba1a82095c85d02551ee642e87b88adb21742b64b3d90ba490a1fbc85d07ed2cee42e91548eef21743bb47fb90ba1fea008c85d00212ce642e9280966b21746af4b3390ba49fa595c85d21852c8e42e8ce2944721745114b1790ba3fca101c85d0405006642e80188503217414048d390ba234a58ac85d23e12c3642e9200961721748da4b0990ba3fa2583c85d22ad2c0e42e912e855f21741574aff90ba3f9a574c85d1b252b9e42e909082f321740bc40cb90ba032a572c85d1d59270634a89c0952346441178a909383298434989c095af06946254aaf8a964892550cb01063127064b68a710d2e270456a8a4722ea299c5328e1b13b5270634b843313822a8455749c1968e2d145a089c116692b5634b84b29383107491389c0959b404c2cb4ac59a4a137255dc85d0146445c3558ce303812abe59b8b5505b62d0c20e85ab1d0d2a8653f8a5e8993028c58c81c1078613224e6c54513992a46355880d0ba929fe7498c2894af3a2474184c11b2928a68e9846c8a4f113429348cd96f62132293c85d034a21341ea85270626480216dcb3905b62d1a016c85d126a392401648c58c5e211e42e9006907f09ec051883f06ee0fea41fc85d1fe600b419990a490332174867827b12690dd61ba81c28f8f03c460e47bb820e05723a4d23902b91cee1b3838c8e73366c6f785131bd918d607f90528be318d42e2824c8bab028c14d40ab815601c229dc5c50bed14e62f18e568a1f237c31490d689d314e429d440f850e24d21bec44d1d610a6631783352429087610e8c9109d23a42129c2b50f1d08761be8ee3190d083e1078b0b083a2c32107c419083e2c5a0ead181111104ee10d819881a7367441f8aa880b7016c67080e119a1016e06980d51c51001e023821d1db2030c8b9800705322332003c21d008e3b640619173000e15dc46640079f1a062c00388ed1f1a016c0c98cdc80b704ec003884700b6011c76c80c322e63e3410e820f103215c432b816505da03343e38083081e340c6ed80fb080a2c1c0e781d503ae36046e282531bad103e09d8007108e015402388ed043a083c7c68ed900b6059417680cd0392103c6998d23080a0fa4843440f8392020c07d8bad160e101452b413b800e211c0238ed91f1a087410782ed01de1f1c4768ced1baa062c8468d2c800f3e340c980471db223b4077800719c2011c76c80c322e63e3410e820f10321f1c06680ef05da195c2b8805b108e001c0c58165010604ec6828de101f6103c58381cf03ae29fc6c182531bb904ee0418f8d0f8e059410e8047041e0bb476c80ef019a23b4287840f0275143e0e48b0701f6347a003c84700b6011c76c80c322e63e3410e820f1032158c0b282ed019a3b6c3e388ed0be2143c39c83b304aa2a443a387491dd61cec0c5856302ca0bb411f80070b363c0407d87bb028a33340ea85f50baa1f9c5aa47398a1e23b47c6819319b5143e10e8047041e3e343e38ed9019a030c8b9856300b6)) (q (ReplayFast.packedGroup 6 0x16d468285b708ea10fc2a983812222188442f8c2288eb1a5454b424d8cba0932207c27b025509365f0840f02de11d455b8ac70c72093420f852488eb11d44bf897712b6489c20f824c8a4b14943e044758c72197c3ea85350f5a1e6c09485b521e60934683885319be2a0463b8a78881f1a745f0869d02de212431c865f0fa63ad434a840f0de62a72207c695025218e432f87d31d6a1f543d6879b0cb633b4233840f18de43cc683843d01a616dc23a8f03076629ca424c6390cbe1f4c75a897712e616dc3d1c6951305103e34a86390cbe103c54e465d895a05ba30ec22f0779181632d84b28a6f16d4082447da1e61ff45f0416f82de054217ac61d10e905be0b7892105ea05bc4eb42f585ea05bc4b442f585ea05bc23e86971346290452284c9858e45aa23ec9a314722904913841f145d0bd632d80f702de0bd44d1847d14820b1c8b58697148911f633187dd0f2a28e451d8a4103f214d43469285045e330a17ac16f05ea28ec33187d50f5a14d45198e9319c50bd60b786630fba1e5434e8695147229140fc863321f228b451b8605106105be0b782f5121105be17a896302de26a417a847d197a196c195820d0c7219743ed87a30cb6256c29b84c90a7a30f403f87299816307c036896c899308342d4890d1b7d11f60b7897f05eb0bd423e8ca30992489c394869712751ca6497841f1249132665186390cba1f6c359891b0d2e24645a6841f122d11f617a816f126d0bd663a82f508fa328c34b89f088fb0bd46518c750d2e26ec913841314e6106c3558a8485eb05bc4f68c75109226a40b786970c7219743e987750e523ad43ea877d0eda300c5498add0a7a23cc47484df0b860bd45518a6f08fa2ac427d8a5888fb110479f8fad02360e0c2648a8085eb0cf40a1850508fa296417a8ab1072a09148164d01814608042ea4a619516107c5304c7597ae21264248c7502de332634b8d0098eb05bc4248c751a1e489c2098ca30d2e29cc20d86ab1991343e63a88490cb60cac4d4816f0c7219743e98eb513da1a5c56e8c03067a14f461e8a6f00fe01b424f8c5b15463db47ac4c759a1e21264d486390cba1f743ca8d1517c2212491384130d5641c4533841b14f521265f089af134a07e463a88489a2b26a40b786390cba1f743ca8be1157a29640fc8c751df2146a689c51f112d344634b8982935326a4688816f197b1a5c65e4d1182de26a46888cb98d2e32e2505c65d0faa1eb44f68a0b1525344668886390cba1f543d68ced1995344631c865d02de26a43ea879b049a214c6644d0f82de26dc651869713752f06785829a935305bc4d4865b0656083460585ab1b7d26a60b7865b06562f0412685ab135201b46338c1b810240548df9232935326a45e0c6390cba1f543d6891517c224dc498892f19da489c20e89269417154c6768a80935318e432e87dd0f2a1f543d68be1135e26dc4d881f919da212694289a882df2f040b7869d12c6083432d832b18363e346058dbf183e16644248a0b1b41306e32d84bb041a196c195895b181636fc789813d1f3246fc3078261117d305609e855f17b704b40928b2a9783196c07b816e941717cc3068db50c1e36ec01b8dab077209ac60d416f82de25e40b786390cba1f4c75a8a0b0d2a1a745658ab711e630545294a0b82de18e432e87d31d6a2a7434a869d0de72b2c2db8ab682df196c1958bdb02de1bcc32d8bc08de718e432e87d50f3646448dd80410fb617cc24f820d181636fc481860d237e183c6dd8c1f1b5637241dc82a304da3d420b7cccb02de2f6c34e86390cba1f543d68ced1a1e282c3798d049a1f24a42a989269a0b2a2c2a98a7a8de718e432e87d50f361eb467691bb0fba1e540fc8f9b0a36137c3794a0b9496154c52446f3a28a1bcc53c90f90d2a2a12379c3e3214105be5ed86390cba1f543cd87ad0896127c2368ccb023633b434a8d051a0e05bc4938853124905be3ee86f303f205bc5238a0b14e5341e533885314f534164d48853134d33ae6758a86881f1f4c75a8a9b149a2a9c479840f24312f6e34e8bda877b0ef42ea4a11883e2842681c41b07e134064f68ca313e1300e601867d15b914ee20f853a99f34a4467bc3b518cd33c65468cd114c133b629a85b499d71eb429a8e9314ee16d40828a4c99d3058488f8f8720d1338e2da8a3099bf2a744298a7697c347044b14b91868a2e425e8c62317a1228e3138be081c3038445144798c7a11e22d1c63b0b45053e201814e879b035c1e64cd980524922536c08514d9094e19782528e670c3439943f788d60fda352c3710d49335e0298f44901f0a8c4074cd583a24a3a2b4c0d50ad12cf62298b3c99a703749764009839a00220a7c1cd029d334629a8853228e16d453a4ccd820a291a665c10513b116d62da8b18998729046618a3099931a5c6594cc39ade175265ec97f1946260a65ccacb1476328c5634cb59ca639741d98e6899672a045188ca3150918668a386190f4132c631287e2995f007c05091e0995b0ea45ea4caba4a2164223ec14308fa3c72654d20d21de07c404e851709be2062653ca7d232a2aaa3bfc639151a1dfc7818cef1555281e0128a06994b00945294ca38b8e23a2650c5cf11d1327e47f90ad11f1300e601815098370a7c7a84b8f8c5a189c8f18802907b2e3c41e4b0d83522c3426c862d1bc9) (q (ReplayFast.packedGroup 6 0x36fa546c7a30b5524661e98f9509b218a434288de8d6b315c48c86b48c63114c3184a1ba0420fea4e8ce5d1ca633e465a40a5803a02924c6c3af14350b6e4e882da904f107c20d898c8f9b34945fb43098f9a209a01ac035061127ce49a89f28ad714cc2b5424d8bee104c1264a6189863a9c2208b7c932f07e44cb477196a22cdc1e28b3e844b08943b84a458b8646ca51fcc09195509a613480ca846714ac1194a3b867a2b8251cc163032928d649a84d69353307c4d48db49463069422c83d509b528be22a9058945b1e242aa4a1b8c4a188c1bd4723818617ba054c0a9031e070a103c2070e4527ce1ea837a93a327444f98b8894172c7c19e8ae293e70e0c1c38b7493a30e141c38b5e938f121456248759d4a21d24e2c57d08e926a61da8db69347192470b497387b60dea4b4cfaf1761253e0eb8d8c928f143426b494598ce36fc0b58d64840f081c5da84e117411c8e1038bbe854f286c153872309c22e924a0c18b1ebd24f62d385b8874717a41d18e70924319543bb85969237130464648239236208c1da83b91ced246e73a8c6b076e39ca465c5451926232c791491987720edc71749178a8a4a1a469c8d30832107c4e348d393a2106c4e248af8a7a309a43acb55166e10745a1485f8bb22732413c941127a107449f482398da0ecc63847cd9046253c20d89448a4b1f3461d43a38a4a0e8a411c419083e251a40ece691ca60fa4672481ba02611d23e6ce03076e381a3d1d0130aea4362210cc7b0842321215bc2b705111dfe7128e23076a3132397c57925d11cae50285908d6b31441d98c528a4b20742924461883e11822dcce6918ce0ee472944758b7211d46448c628cf711cc72f465d98ce39a41db8e5c8a4b2d2c5ab447d88322de223acfc9115d11868c285fe888b19ec18d43a390362d4a1c0cda318550ace59591c5238509363d6921f0f9907ee8938777166905be2ea82ab224104ee7108823079e4912020c041147e05bc0fd813a82df01044b4813b02de0814159824d008235ac4eb865f222e1f5408d876d07010ace126813b00821a5c397865f0faa1db41598a2e870328d48888a32856728d45188efb146509360b784ad0277093409d804102de2f8451c860512d228b451984451c3628da126c16f008204ec23e89688277010451c89690082198c3ee87950faa1df43b68be1056609340b781650cb60e045168a31146632a409d8a368703046c5168a3322223c7c51a8381146d0ace126804112d201040b7865b094604a41d180f705650e8e01289f2849b01044b48041049a28ec5198a7f14610936020816f094604a44eb824d056728d451c8a31148228b45b9841d231e28da126c16f0946010434a872f146a28e452284eb0e55083e0d28efe808301040a841fb894e05ba09ec13d1f3208dc4cc4041841e2f8402083a30c72197c3e98eb5056618e432e404183f605bc02084a30746093422284a70c7229645288525083e291a126c6390cbe1f543e98eb50eda11841028697222e046c126847521a23c7c55a44759e3e2ac2230c6390cbe1f543be876d08c211d4554862188822ea478f44758c7211d470d8525083e299223acabd1c362ac2230c82715250e8e32d83a301ee1182234c8ed18751186780897b19421e8a1d1c3f102de01040fd83a3094625c41d1863912f2451c4b643a38c720e8c529869d094611145468ab71c362aaa1d1c65f07461f52222c453109a234c35a43f18d3a2f821d1c7ad19d90ace4bf90d11a21093654990d1152d07ee0fd820f82de129c02041fb97c2083c75787dd0f2a1f543b6875d008205bc0b2897712de25b420c91d703f6128c4b8838308d20fc4230803901161114820413b88823c7c7d68ebf078a130c01f80fd03a604ec08e420f8c7209341078a7b150241c4292420f849a11d41d18eaf0faa1db402086390cb6083c1c082b31f5a0e0c533862114dd0ace55482b30a4a2ac2126c24d074511d61d1816f0082128c31c865b01ee11d21d1c16f0082128c42f877f074629f23bfc6390aa6294c3bf8ab690bf128c75787d50f5a1e6c31c8cf08eff29a41c184190efd212657f926701950e068ba806680830e04020869d197901061c0869d19920e04695804107021a7431c865f0faa1db434b8cb31092328c5538a731df62a5a424caa30de62a4a413ca8b14c21492379cefb14dd11d65458a750c422a4a1c0c605008305bc25680410c7205bc1c084750cbb25dc4bf8525083e25b223ac47508fb04a44fd847c88eb18e423a897f12ee25bc310c41d0a4911d631c812913f6196c5f0820f08ea14f461e827b003111d6698862910c9083e52c8a51041e14921c0c8490082093632d80f6808309340b7838112f20594020438188ea0e0434e8cb888eb09341d1c6390cbe1f543d6879b07460414666914714950e8e2338ced19a20e8a1c0c24d02de059423a8979008318e432f87d50f5a14d4233914b215a010431c865f0faa1db43e98971104e0e044b9447588ea093454e8a8d156e18e432f87d50eda444408d843f0fba1e543be8ca514a632a47098ca688eb093431c865f0faa1eb43b687d302de059429a8467229642b40208ceb08ea332c50585b51a0a149420e8a7510be0e0621f83812222308c3104475849a18e432f87d502de0594675914b08ce01043d690ad0a6a1f4c75a876d1996) (ReplayFast.packedGroup 6 0x217a1e8c5450bb2496446f83d1050623944b48431a18a2ea2141c54504fa1f8c5f242698a8a176492c865b221200441928969181a04b4094807f18e200ac141822b050e45ec3528a47134611d4218826907ad31c609681250bb244244b4854524b23c8c1b882f718c31a746984c0d8bb2442423689698c4a112c566484d98c231942608c0c907b25a441e8b9e8a470f4c4268de9161a18a42918c709a0b0fa476a825499fb1f543e9877d1d6a2dba67cc575075d2f0e5e1805e99e30ffc1f187e099d71b943a08473081a4a641644cdd806e01c493680d71b4d25a641e8968937f03244df491f858e247a50bc2c7142d26fe06082d4937b26f44df4ccb8386332c0e04cdb892e032476b4bd999ba2f641da8cda97e334745f883b51a35338e80a9027030a3c5a66fc1c30382076c8074a119422106420d8a20942328445094ca18c4a3282647ce03081a38225aecd1f1a360ecc68e499592fe260c2e5897a8f4f188c3d347c78f8e0a6a4c4c41f16b910862108c8e904f2624413899496eb19648e28b751e45334611b879c884310841db83b91cf933363148c3d15c9332e0ed849691fb196447e4c91992218ba2b7c56f0d69332660e83f89987113484b9114997b13ac65cc515221635da659c7790fe132ae60e83fc98ef169c76c9294976b195c63b483b834a2ed47fe407780ee16ba3e1c83b0f8645cc18c80c902b930463268c1106292d163dd8b4491fb0b9447e418382b207840c190ea995308644fd4ca7a0420f72651c54507520f441bd4ca18c5218b45774c8d870e29d2644c3d116313216862801880cb1134032443f887e1e825e1d1ad21463c225aac3c3233521d680983fa88fb21d45e1847d16a9069e1a181a6928f11344a342cf859e009263bc86b020e20ea63ac2e103f5217e92c901310bd309e67e8150981709f40164c0391da3ddc585c0ef07f91f8e04e87e2849b171c12645db8df23c8a049c62d11010056090921c80230104008827f1762004405180930be6196c2a8869506a22c2c217860d0c2617547bb9109064a00548a08ce51c8e382c716802f054a176a585cbb10d56004228bc5d503ff43d47e040159f821752008cbb10082024c008842b0cb610bc34a89d91806104c0ff86130c0e0054195808118ce38b432d832b0aa208ec6f889e504da26ec8bb89ac802b10ac217801483ff024c3068010802b309c0ff8c0a8023024c34e89d90cb62ec402080930aa2005400885a70d2a0b3c14387df065e446c5858313119612e2008c65b064a2ec402080930d2a276460189e500220b3e87a8c6d162d00562a8865b064a2ec402080930d2a276460186630fba1e541f08c750b4e39a44f280111c8e0b3c58b801d005e027c0938c2304c2339464381f11c16020c06a808d053a145c02b80150d8d0b3e37c82850c12080c716835f1b7d004673487df247a0b3c73686150a2600446df4c758bb2309c67f820298db0f441fa4093976231b405191ab0125206e40d83f498e30fe42e0809911810c9e1e88f22812701045d8865b0aa2024c1938c6b10962fdc25d84b908961a7c862865104463c8a635c0a30baa09e46a483fc864f196c2a88093064e16ac1688c6a961f2464601409397620f8432d855102ca0c9463680a3161e117c09484a30382447c2d58d6519ca34848a780fb207e024a587c65b00822c3c1e9869f1c4212ca587c66318da010413f87db0d6601045d8855114b20ef44258b0f04fa049c11f4c6f84fe292a636c55105a2196c19285ab18d738b44ce8c57858e27b2613cc2318ae309a48cc1a5123100b6707802c98af068409081bc98a70f446564c51825a301a4a7cc51129e34f2628c1cf03a6358a626cbf70d41309e37c82871e45308e0938c06909b0f4c4264c0b99fe032a601c3d31bd206945868ffe97f746b40d84bf780562fea58bc287162d2f6e13f8962977f0f4c2298ffd21ae079c5df83f9013609e40654bbf84f230725dac3c321412dbe92e8b6f23512ec6446804092df25bc59b897892df2ec44b7429185222f025d8c88d12fa25b423288529753151459a4ba586b23e0c8f54ba1952e29fc54247f789461fda1fbc12507ed281e06f8d3492cf281c4b347f7895e31ba344c63d0d11095e0e3825680cb2b5c03243bb8fee0eea1f5c5cb23390eee8658419070a214c27284eb07d645c41dd4b93889a2cd2451c57d11452cde0808b3697131a5c5f04b7d85c2276259bcb7d0d2a2cda5bac15709212cde32d8b7500ce2cda4dac0d513692df632d879c96eb196c34e879c96e746749148b6f8b862dba59bcb7d166e25f45ba897a966f2dcc32d8b3721692df634a8b7296f343cc09584b883ab194c1a381d496eb20d44bf4b73989e2d5e3318b538faa1eb44be8983232e25ea410c5c1099a1a423f9c62917b611b23d3c6290f4d1f8e00d812d06e90a3e61288208487195c12187f3051e3b1c5c9822b0d0649ac24987e28153062c05445858b0a407c18a4b51809e3c8a29cc53f163e14e25a6c28700312d2e076829a9687106c8388a66967f29cc20d8a84966f1a542d44b1f8aea3bcc86c4291814e030c14846ad83ae1ab221cc0c108712b8e8108b1895c308744e044d39a92134c87d494d9656264a284c0c10a1125264a683c512912b362a28acc8f331e648c845e78bce032a3e6c6511c4214043e64ac5920e)))) (q (q (ReplayFast.packedGroup 6 0x59423b8d85073e11bc58040b781ce37ec0718c3b01ea381c15082a31bfe38342de80b707b20d9481087b10d16158c36b40b781ce37ec1518e0d01c630ec07a810d1c0d000607a8e071c12100c00087231c0a0dc405b8ccf01c6039c61d8dfb054618c4706876716b21afc086c09b0bf6380445f8248816f382400087231c0a03d4703840309ce02dc36586cf0d7e1dac3188dfb01e203b46d08c3b0db626d40b68d08816f382400087231c0a0dc405b8c3b01da03ac6fd8da1054638345ac85bd07c23bc458984711bc63424086821f193902de3918e05016e139c0668d1b1bf603c46d08b671a1205b47c586da9a370dc41518e0d16b20f840474b6781ea381c20184e7019a26d4362876b16cd26d603184e70182346c36d472381ea381c20184e701821c8c3b387650d7e1cf43aa86c9136a37ec07380f101da333c6d08c3b07ca11c436d8d091a37059423b848d0f7526d607a8e07054626d466790371c0131c689986d8936b038c61d84e701ea381c700803707c609241b483c9071e09b43cc472389ce03d470380cd084613ce1f18e00800303d47038e090806000466780e301ce039461d8dfb09e618c47028cf11c0113ce61d80531b4203d4703840309ce03343b180030662059423b84f31b0918c627380f51c0e033421183e10c61000e02987670ec61afc004800300e118c677984e701ea381c066842901c217cc7068e0b0aea473c7fb86310e45000607a8e071c12100c27380cd010600046a6805503ae1e5c638400181ea381c7048403019a00046d080eb1876014c68d83311b0a30ec01884e701ea381c06689b50db6348e35e86c91a3f229404649b582ca13ce2468b008003020c07a8e071c12100c27384f308de346c0048001202626d47024d1b89ce03d470380cd18e31d8c5b3c423114b0fa470044f39c12073404180f51c0e100c27380cd114a1e5c2798763097a108c1f083e516cd2296273848d1149139e2738e0a96cf3bcc70244e79a3603d470384e719f215d4700846f090a31c487e8e0901da038c0758e0516ce37ec6678da11a221b1c39b82130792053c2d686770dad139e70684e71c0134767ab8af289cf347470480f51c0e101406683b9187603b407180eb1bf6333c6d085f507d2344428984e69a3b03d470384051a3603340609265090a38047028ee50772021c1f18029003e30ec76f80ed01c647bc6d08dfb199e353468882a300aa07243864d1b81ea34667038e030766380268bcd85251a353268ac1811a99344658984711bc634240c58f8c9a1f15444e040f581ea37ec07983611b41341e1af8dfe9913059423b816d0912325c68443a59876368436d816508ee05b468487bb08de12341d28e0298eb1eec6844c719876381c1dc8e009817368461d847702da3fec68440778a6a028c1fe841300ed2ea605191ac8bd317a47384665961e0092327c235046e25322f5c29b013a302a2f3c09d05350c768e2831c89a717bc2f385ea85030a045d49117175e042463880a309a60f447d28b1920420cd46fa912889a72ea488b8baf021231c4269920f08d5134e2ea82ab17522ebc88b810905022cf463881a509a64482140c6230abe2ea488b8baf021231c405183d11f4a2c641408df503610a065d49117175e04241e885870cca2cf43118c3d0c4e18940ce82810d3e193c2d44c71991214fc61e8c6184fa3c8a606c59f01ed2ea62968b3d1cf21aaa59ec69901ed268e31e85c7227d25a606b90248cf739bc33d8d6691bf2bb400887908d1b00c4067868c90170da41f3868d869e1a0e91b808c8bc3202c0b34567897a141a1d2d04d074a39542b38e008b1b0f0c2e190d902a115b66258ad7034211ac2a4cc4f241d11ae595855e850309dc14086aa886308dc59c442b8e4a09d2210c47514e10fc651d8a8487a308dc11a8f2282d705ac936421780b2021c2038f7c8077085c01d826724e5093e0e181bf0212409a121c1f913c902a6040807f0182006c0ad406b891a057a027c0a90082195c03590f3015201ac34e91c1049e013c13d8998809f0f44054806b04861a748e0809d0386063c02743d1815208bc1bdc68d06ef14d40a842699812165a127c2430d3a02a403580412382128c3f186630fb6093c236899904b232c2127c5c31b920542121c06b0cb61a7437840c583d21eea035c46b01520104062865b00d604b409285491e46089c630406b825a02a40208129018a196c235832d024a1524791856d237e31d4306824304b601ac35242438cb6165c1d48c60818b02a4020812d024a11ac63a80c50cb61784235855104862fdc12780c110922762127c5e10d3a34c42a383a9167a0f6c5ea424388d604b42b68b34818b02a432d80c5089a43140208243166a0f3c92d8268848703142268242818b031431482438ada11b2062c65b018a090c215824f04d2431459a801084d30dec1d48d30849f02a41218ef10c1a181c2c6424381521aac1f840c5815218b40628011245e43ec3408242818b113c225862d01524ba41ef805d15ca004434182590c060312054c24f050e1514134865705c218bc572827f17da1a5434e90bf24b21764809858d0c1a43d4283865b097202a44ed80d30841093e13486570a8a176492c83d10862007c1bb83d506e2408412785970fee0bf403f860d0d4b11d452344318862195c226844b0506) (ReplayFast.packedGroup 6 0x468c7008091806241343a186c90115000e03181f101ca38240e6816d1a1211dc08380d700a6059400181e903c636140488f8700d6323c701846f010a37fc024800104563c8c1b291a3073e1d147be82a1055237ec706829520a902460f480c905c20b8c01acdff05120a54002c35f1bf5000e024862b0c4e039423b810702ca302c3a4830d05c20b8c18e846f091a37fc09c812f026a0d947018c8f1b0a0fdc04291a3073e1d147be82a905e63832000c035000a38240008da101ea381c289840309ce033405b84230eca1b24048400180021b2c06080c315d20384667400181ce342406080c315d2333c0758c3b000a382400084e70d7e1b6c0b48d4d001e380c001810c81cf03040618ae9199e03ac61d80310002189c31684e701ea381c08580e701e208843508365047e154470083e9206e1cfc1c740f18182030c5748ccf01d630ec01880f101ea381c27380cd117e348c36c40e781e203040618ae9199e03ac61d84e701ea381c02688bf1c021b647d99036801f0444246807c80130fa416e9036800b000427380f51c0e0334002800f1b420e9470081ad1876084c66e86bb0d7a1b0437a86c90e0e00246c2903703fa333c28880e70a1237ec25e835f033637fc07f83308013380427380f5001e06b41098c3b19ba1aec39b84290002381c0608115035e02bc00441ad9c0203d470380e3199e0fa40768dfb08520004002800f1b420e9427390370d8e1b3c37a876b0e2a38341f28733035a21e46a684ed8c6a36121f2c0ed001e0f92214ce0101ea381c2148c3b04262f4c01ac035199d10a6700800f1b42139c07a8e0701da038c6fd8ccf07d240dc367876b0e2a38342f08d0687cb37ec6838da0874b072c0e48dff06631ccc6a64249874e3612109c00f000a00043158627018205943a48476801f380406180c115d2333c0758c3b01ea381c5e9800f1b0a03040618ae9199e03d470383e9010603ac61d8053160e37ec00280010c56189c27381650e9235340e7880f1c1a4afc6ff82a101ea381c1f484e70106014c4078e0d0002189c060862b02ca1d246a68031011e15a43da86cb1c06381435f8ff70aea31c2007c0c101862ba466780f51c0e0fa40758c3b000a023c36387370a4214243518009897a084a002c0f51c0e11bc7008009000a30ec93686bb0e821c4400742138ff23812004c009000b0014007c4851c05001670080e3199e00f407a8e0707d211bc38887430d920012004c48908de380407a8e071876121470187110e861b2406080c308ee2ba466783e9074900160718213199d000600080091c0600d4667800f1c0203d470383e901d636840768dfb09ce001470687150eca1b24688400580b203d4703840107d209246ff84e7019a001441688790a2211bc2118ed30e2109260758da101da37ec0418cd30d8e3442002c03d01ea381c1f483670802016427384bd049236142688e050ff220243ab846f0e7a001412acd0f071d092601e80f51c0e0fa40758da101da37ec27380cd0fd2095c20882a101f203f422f8dff1a1217840228ff0800b03ac6d080f51c0e100427380cd17ea491c28884bd08461d9437b87550d92084c3898471000a381468484d10316325c6c2884f0335003e01a8ccf01ea381c0048e030002030c61d82491b422c1c198800f1c0208bc0618da1160e37ec07a8e070062139c1b383a50d961b3c3a2873d0ed61c4412a838f0e2a19042b5878922250e96018821286c311bc388400f9bf6378c0078fb316250cc601a80b7199d09266678c3b01ea381c0f880e517a63802109c0cd011903966d08c89187500d60728da101ce0d846fd40098002382c242872f075d000600080031c06382c0048cf9075e32c47734009891612043f240038182030c07a8e071c12144c6d08ae9199e229406080c301ea381c2898da115d2333c0758c3b0062014c0788dfb0806139c066808f0d961b3c3a286bf0ed61b6421282c31dde13b401a40019c12000470180030012333a086c0eb187603d4703840309ce033405b84230eca1b2404740b781ea22947034009801203d47038403016e1d9436480e181ea381c06688a5012102de27380f51c0e0334211842907c20f942f98e0b016e381201ac7111c01002670680351bf603b461d80f11b42016427380f51c0e0304004810d0fb21d9c3b186bf01c2084c36d85d1029e059423b816d08de31d2086c0f51c0e100c27380cd0b9a341470040e189ce03043a286bf13d61c8436d846f1a9a05940b68c74801336840e6808301ea381c20184e7019a03040048f7d0d761d141d240358106016407a8e0709ce033415185f501c2281c3b28da10d9203ac61d80311a3d000e0008e0300b2382427380f51c0e039c0728dfb1b42000c7028087006a383415185f5140d00d6702836b01ce37ec0718c3b01ea381c70484e70b863804201803719e20f8c5f987670eca09b439e8755071e1e641e4400f987622fc01a8de28007039c6fd80f51c0e100c27380cd00061aec36287410ed6003c21180e106ca0f845ac8e0c8007039c6fd80f51c0e100c27380cd0006108c21480e107c217cc7058e0d016f2d6441785732041003e27380f51c0e039c6fd80e11c1a100c06684290be6038c61d87b10ac620ba001c0e51b42038c61d805901ea381c20184e7019a1d9c3b18745016e00240018331001e)) (q (ReplayFast.packedGroup 6 0x30ea03cc013000201e46a686ed007a14440018c3b17a6381c2958da103922fba03cc0130a22000c000810702ee3f0c704807918762f4c703852b1b4207340fe87050d7e039c36d40918db6033c82d40759876000c03a86db22824a547c08cce80d700041f083e9014e333a009c06b0006000470086ed1876004c6d08189096a11bc0818e0724da1aec3a086e50e22380c2468d4d0bfa36140d981488027043400086ed1876035c7008037002601ac0018137026612a40bb8d4d039202447728e0323460d9c0388a630d761af423986f50e16382421a83e1071e15444e0850d2512079c2764091821a3804703809112d9043600086ed1876004c70080030206381c0868bd3199d04360488001009206dc6c28699010a071c537894101be000c0008c3b00a649b435d86c10e0e07f420b8797053a0b1416a8dfa8207004c000889081ff000404540139c0201ac00184b309761e14237818b02ee368461d8d4d01ae00dc00980710d761b9438c85fd05da361407f81b70f96333a07fcbb11315004e0098e010122382c3068e068027380403584bb031630ec01b87851b42035c0bb8d4d096611bc08d8003021a01c435d86bd0dca1c2c38c87b70026040c07f855120f20e441f0846308661dcc70387dd1d5e11f2086ce010002024421d8e0681ff16ac705408b87c210d2035c00f1c0e03fc1f0806b0946022a07fc00f1c0e3804048845f000603fc251818b187600dc93686bd0e161cec1c68e0306d203c207fc00f1c0e3804048845f0006000449f8fcf187600dc93686bb0d7a1b94385873b071a0e4c701801306d2154470289c1202649944a1846f091a382427781471a99024600083b90dda30ea045ce0100060fa4667901518760ee4492406b9c02003c703845f000600040358e030dda404c61d8e05077200dc93683e306d2022a035ce01001e381c22f800107660d9c035812902ee06240c580a71a9a368461d8ccf006e05ac1f4808b98e61af2035c00309721a641844031800210d2007c00110de382a001c0031b42003c703852b1cf20244667806b187600c406780530106003c70380031b420594705814b0c2238346fd82a301161b1c7c2927d038a4a8470440f5830a3682048c0031b4202440dc8d091ed230ec0b48d4d001e1b447034091801e381c0018da102ca0004048852b041502467b48c3b001e381c0018da102ca07746a6816920d63422007c165000203d40018da101fe08240078165202a024470180031b4207746a681e11c1211cc07a841302ca30ec29281691a1204cc24f8a6281ff000c6d08165041a03d600780031b42059400081b91a1203d461d81691a9a077410880030a5a368207acf69001d02460078165202a003c20980031b42059400080911a1206e40248ecb01ea0dc487e90130caa08240ed91670a8a485a07ac3f505e1024661d80031b4205940b48d4d03ba121a007c00f1c01023e06a929f0119003e0b28001001e0ee40408c3a801f333c035800f000636840488c3b07d203540b290370d9e1dac3f084250a2217cc66d400f80d630ec667808f0e7a01ac61d8ccf001e023e1f486cb011d003e6fd8c3b00a60fa401e8083000636843a286bf0db231c445f826d001e342402680f501fe380c086848d02e104360298d4d021a203c70687f519f20d9422a848b071e1544626410d83ae0504704848514c503fe68480031b4205941b3840107421cec388838f0c82117c2378533026205c488781b31a9a1e946c281cf101e15aa07acd0900a600a407c8107021235346c281cf101e38343fa8e0306ce10041d08711071e19042748a2d0ad5003e0018da102d2353407a8e03001e123403e8029022608f207ac3670e220e3c2378551109601f2072c07d1a99024620284031c1a288c704407380023d7a001c003187601ae0b28004806b4054667400580020202001c1f102ca018c0b684771a12041c0018005091a01ac5da83ae800b000c03181f101ca38240b68d0908ee041c06b81651c0603fc6c280f5000a04cc22f87ff1c02468c01b8367025e08640248ccf1016104470283e107ad00160f483370192041c06b80631c02468c048815f062e193425b81f1037e117c0f480c91c0600d401b81e901ae018c10f80050d7a01cc45f82951ea900166ff870b0e760f848b080048123018c8d18e01191e380c083846f0906123c0488ccf009223148bd881281eb03fc03181f101ca323c701800302da342423b810701ae05940008c0b02ba19642378483142a03d466780490ff62cac63f84a11c02468c01b904d0e961b140398c4d18ed03d66c28c8f1c0638240e680d7020e0574237808501e903fe03181f101ca323c0018e09039a05b46848477020e035c0b2800103c6441c27f810d01fe333a086c343027103fe7018083160211bc0f180f580a600040738e01209a1d14070cf7d016f0a74065400380c607c40728e09039a11dc06b805302ca0004313862b0006333c0418031016e0c3417082e31c02039c0708e03191e03fc07a8d850217078c06540f5806238240e680d7101603d470240ff81920a743a48f7d08de1d1482640f59bfe00c4029808305e6383404582a90e1903c68098e0481cf38040188063234603862469013160238144058d84816f000c667806303e203940b68d0908ee041c06b81651f0e01ac2378e03191e) (q (ReplayFast.packedGroup 6 0xa74000848d075e417c7058dff0aea0aa470640cf80de35340628dfb03021592062c00105420a8c6ff904b1c1901be0098d0915e601bc61d8131014901be77586c1053a004c684806f1c160b047e68dfa814f184430180a6816f00d4702800f00263424001800100a600cc06b80710d7602dc034407987ce07da039d26f0da5003e704807300f2003c68c40a591da333a007ce090a3a003a03cce0900f201ee06880d708d2333a03cc0351c0a01cc701840706d601e470080a500f61b9c35e80131a1200fc02c8087000600040388c3b018a1b4c14e80cf1a9a03ec0a28bb9067637fa067c1eb239103160e381c91a2d029670080351c0a01cc70184070026342400185110a3a381c06f83e3006e108c61d87650ed21b243838471199e40540c083cb1a9901ee38587550026342401f80351c0a00040488e07086a0f8403d83c681231c2c3aa83e30ff201ee1c784bd0aa22704283407980e6380c01a8e0500263424237848917d2033c6a640738002004c03c848500e612147728373006a01ec3498bde80f712147728373002611b42594079890a147421d8ee51ef2010e34c84b2806b00d403d8078806b010c66780351b42004c68480391c0200fc001810d07c2042c61d91a3012101ee01a8da1039a010c66780131a1200e406880030002404c237848d026a35343738d1d0d9214440818434808703141f98e07006a36840738e090a26100c0528e0301be0f847008003000203e42378133026a1aec3b186ef24da109c3c38c3b0be6053c02190150cee01ec254869e81f302940a340e7814a499470140e18006015402988051a9a060461d40a5806a368406283f31c0e037c0098d0900b210040738d85010a071c05280bd0df64022052c0f901c2000414e80cb03da37fc15482a11c1a37ec2de8295014a0a2a07cc013006a06f4073c0e1018a0fcc7038e010766100401a8da101be000c00081e701960a7428f86a308de12246a681c902a5038606283f31c0e00d40708da0818b043470380351b4238040098d0901ce031423784850912380c6a6840107664134067ceed15e503160a380e70a3e031461d880101ce00d400986a3037903160868e07019e039c01a8da10026342406285110d461b7c6c240c5800604347038e0124da1b04383840100b2039c01a8da101be000406280cb053a03e46c2851f0d4503e604281c712d1039e01a8da1021a381c070c0df000638240e6851303fa1c0409981470006380438286bf24da30ec3a28e090e2200160738004819f38041d98146806b033c667803507e6126a01ace070292051c0018e01006a30ec93686bf01b6014c0a4800101f235340be810f03ba05846c2808501c2074c0e88e091bfe2cec1a58bdc81c3100400080e081f310040a480e50006380401a8c3b24da1aec37286bf01b6014c00082c91c1214843518b3b1b0a0a7404281cf1ef903960098d0901f203ec07241499c02000c09986bb24da30ec01ac18f006904ce2378e010e821b943888e03090a04d47044035806a033e06780ff80024c42067cc3b019e004c6848e01007e000c01c852b0266468c07f8090826700e409980131a12380401f849b090a0f84704808d211604d2099c039029204cc80991a28267004c6848039029230ec700803f000602441f081328293063c8d04147a026380a0a0c2c908e61bbc3a5904c821f043c03e4139802634240ee81e30492368208ecff500e100e670380131a1200e40018e0117a640dc61d86cb0e8a1b8408e80131a1203ec07e8d4d1b0a06045a48b0106c2380a047c40107d20ecc047413580263424001846f091a49dc6a641078a56041c6d041339876000c7008bd30936381a098c0131a1203ec01c800315e61b9c7a5811c82170f840098d0907860fcc0818e01199e1b2c36686c9010603447b98707026236140858b49202635342378af28263004c6848413000603f43478257233617f46a681812341042e0098d090216079c2688a3d08de122408acaf31a99042e70180590026342400180011c12323c0e680f50da640c414e810b1a9904360008442820f000c288851d03fa07347044103802634241f083f308e2333a07ac46f08e6039c5808d4c81e303ec16440e788e63452062c00303d607846a683cb1b4101ce2888e070006380403980e7038a38042888e07000600048098ee51c0a007c04383ff07c63b7c7af8da10302037c6a680550796409434b87030e121d543b583c9084e16b42e485f314063832039ce010a22381c0008073018a4c4461d40c580060312039ce010a22381c0018da100e6039e61d80c5806e03c2039d01300e635340c0800480e7381c70283ff010e037c2888003000201540e480b7204901ae0c09048806f49b47e88cf0802701ac7028037002601cc80984a7093e04ca035c0e71c0e00043768c3b07fe01aa03cd2651c1100de00086ed1876380c01b8e07080201ae0358e00806f3804009852b1b42147470481cd00021bb461d80d7191e380c02c8003076a00dc03886bb0d7e1d04675904d1a9a11bc0bb80c510221a5c6ff8f7d067e250a035c07300261444001806b24da3f443f04073802614440018079199e01240dc81b71b4236140e38e0101ce381c06f81fd0e0a1afc9368c3b031601ca03cc0791c01039e2948012814f38341518dfa80f301e406780d101ea) (ReplayFast.packedGroup 6 0x137c85e80ab184e029e1ea80a6815701bc558844d00f22cdc052869715ba1f9c26f90bd0ffe02ac84b853d0cae44945c984ad093e0dc403f8a6f126e2c0475d882305fa08ca055c1e506664322052c0a500de2ac403c8b37212e290402088e9067a170c3f38e3109be029e10f8f231cfe296203cc06f1562113403c8a4117623abc3e98eb50d2e2b7447984df219e296203ccac70cc61f543cd8078814b1a5c56e407980de2ac40358a8100f214c42998acf0cae2fb4048c2e114b101e68db8a6e80df1a5c56e8f2d095a24dc03c849f154501ae035806f00e3196c52c827f002501ae4bf806b00e22b72037c06f12fd01ee2168f3880f31f4c3ba850514b2317452040758c6e463c75c886880e33cb43ea87ad02a201c45638ced13d901c679687db0e360a043f9855f045e01c42568a6f126e26dc039c06d18ae09ca038c28112cd01ae4bf8a5900e601c434b8abd15ae312c558819700d60852039cc29152601cc558897f0eda1df431089ec80e725fc039804112322962039c97f15ae2962038c97f00222b1c037c28113d901ae34b8abd094624dc0fc869315b6198c3ee87950a36104c034c6ab13d9015634a893680a7012408481b7025d00fe34c89388073092c000403784fe248a01ac2c7122900ce3f68c68802727b400982c71339004e168801313c200d401989e4806b129c2d5832d1c5900ce4f789ed1082107c4ed401393de27b431b87c105a216ac4ed8e2d065a064c62c83b91c6900160028ad0801f2cd48f140059a1a39c2001c0c3056249d2000c0391876003c0028da1006a381404380131a12000c0008e01006e11bc01f8e09081200cc1dc8e0b1c0e12342958d4d087603ec0eb80a70c223dc406c8dfa806700fc70480371c02004c6848039187600cc00780051b42000c00081351dd61b049368c2f0db6381c06c8ccf0a5637ec21d8b050c2201d201fc037090a003a01bc0371c0e003c7728373075e00146d080130002382c295843b08da035a01bc0351c0a38041b480131a1200e461d80330006036c1dc926d006e0f8c83c86bb0d7a14442a88737012227043fc88391c1100e600280ff1b41003e01c80051b421b4400740399a3200146d08039199e381c007803f01b6014a01fc0351c0a00fc7018be90e961b140028da10072333c00780131a12000c61780539f2630ea01fc46f000a368400781dd006a38140098d09000600fc61d803302fa03940878d8500a614842958e091c0e14940e984c101b63062029c0051b420004108403f88de00146d08173001f00146d080ff001d00c61998d74801f004c6848c3b0066003c6a680fb006a3814701836b080e00146d080031c02468c0a080311c1211bc0f08521007e381c802850d097a1c4c3ab873d04a900fe0028da103c200d4702800324da1aec39b80b50ff100c601f904d0e8e1d2c77586c5015640c2007c00f1c0e0f84086400f806a13cc70240059c02001401c8ccf001e381c28980351c0a000c01b8468800b01bc700800f039a00d470280131a12000c0188071000a333c06883e708e2029436586c70d9213847b98069015a2bcc0298e031a9a30ec09a81e300d50016018806f001e073401a8e050026342402a8e0300f6085c0028f7300f2468a02ac07308be01bc01a8e05001e10240e680870002010c24681351a9a3bac02a80cf0179001603780131a12380401f800f039a00d4702800300f6085c3a286bf000901c6039845f00de00d47028e0106d2004c684803f001e10240e68003016e380c03d8217015a1d1435f8755078e0e0c002c07117d2001461d40b7806a381420480131a12000c000804308de123409a8d4d0dce1ab43aa851101160f1a021c529008610ea056c06f006a38140078409039a021c02c807b0da500c603980351c0a38041b4800f002634246c284c117ce1bfc3ac834f07c20f9c1c18ccf074e30ec80a88010b2a00c2039c0131a12380401f800f006a381400180731b0a03f426080ad023d02961f3837e80e714a40008073087501e640380f5022901ce70080351c0a004c684800300e6078c5b48d4d01f601e466780cf0026342407d805507c201bc01a8e051c020da40078409039a021c0018f710da611bc23987551c060f1c77284e109e227ec34a8b8280e701bc0098d091c0200fc01a8e05001e10240e68087000602dc0628073199e033c0528c3b00a63df435f8f7300e2468c7058135075e035e2ce84b2814b01cc05240cf81ae11a2039c06f1c0200d4702800f0812073404380131a1203441f380e100e50316009837d08d902de062806f00263424700803f006a38140078409039a021c00180011876014c06b8cd7016e3df48d18f731c1604d421a86111dca2c647a188be818b00d4000843511da0fea056c21b17cd01be000806f08de02b461d80052496380a002c005001d02b6031806f08de00d405691a31c160ebc2ba85791c1a422497482a904a637fa056c06300de11bc056829d00263424700803f001e07c4001800100e21b0438380c51c063b9406580cf032a041c4fd84b4818b000c0098d09007e02b403886bb053a00d47028409000233ec67585631a9a03146fd80cf01ce182c26940e79c1a173470580a714dd033e01a8e0503c634fc09c406f815a004c6848e01007e00d4702800300de35340678c3b01ce380c8d1811c81cf))))) (q (q (q (ReplayFast.packedGroup 6 0x1f420d4c3d317be435a0cdc53f075e28bc1d6418989d616ca0b8c7c7038500fe01f83d8804705c401140a9830202a20c1c44b194505f60ef818282e70b944fe41718a462c3a0a9c06f15b5053e3128820829700ac4f94149951a16a209cc5390dd5023e24089c6807b00f404741338d6e187c23d41318d661d7c3cf91b7070a14c45b9400380062adc0a5815102922af40998130800704e455c8149157a052c0a889af058e053c560916b157e166c324853d0b8e04cc53d8b43086638ec75089bf000617b20a7c69302922af40998a7b157e198c4d787db058e1acc5a185fe828f43445a341418eda1df43104133829e051c0a7815313ca198c3ea876d0efa04cc545897714a2188456b8aa8826705240a9814f157a050455b813915722794099897682d7312c0d482770a5e032a099c6630fb61acc09981510c3a3b02099c4f9026609fc141415382822adc0a98011157d054e349814f9582052455e89e5029605444bb828100ee2ada0a4c9e5029205445338699157e053c545861902a5053e34c814f02a72adc34a801712ed053e34c8abf02722ae402789768273158c0a78139157e37ac3ea87ad1582465c0a58150829f04e45608699157a172c4d782c70bf2052c3df82d702a1052e0a489e4827304e434a8abc829309fc528413994a204e40a3c693157d05064f2828112ed04e64f289af058e17c45a341378d2617a209ac6a1120504ce2f186f8826329ec09885c715821a4c29a8a7b157e299c23291b6826314d47628a66823b012445441158ca22cc4087d283155d042e7de91ac821314ac73c4103923e244a07cd0151616020207ac32d115d039610c84ad026d035619684448013035400440e19bb2373c1da8c2a80ab2acc55280e5150500fe00283de806b00d402a8693007d00d601a89370d2a00fa01ac03f006a03d201fc03f1272043c02a803f807e1284070403f81f200fc49b8925083e040a07cc93b125600fc49b80f912621a6c6e9892f197a24ca07cc91501c200fc49b893b0212054407c89330b4612ac8cf4109807e24dc49d892b0c7a03842e3853506c616bc26f8bc51e4d03e607c803f126e24ec495863d0d3624bc8cf8f070b861fac8448b55125903e649280e112761a6c07c40e1924a2454070893b021624bc01f893712460b1c484810908c1038634d80e11272043e01f8035126d038602a892901c224c44928103007e24dc49d86432406170c2e384df09ca0544287892c80ab24e402a893101c30384484410d8cea36da01fc03f1262242434c80168217042c494892b125e24943bc87dd0d323cb449c410b925618f433b919f125e24dc0858931124a107c3968cb91272374c499410b926e19dc8cf8929125e480c492410989be13948a2892c81f324bc4938055127219dc20c803f126e12848cf80f906b6118201fc055007d041e7a18ee482071a6c49740f98d1224aa07ac6931271015632d80f900aa03d449d40ff84fe010207cc92304fe247207ac69312721a5c61481510f5a2f84484879b237614d42da8927070a249202ac93900aa24cc0a885350c663cb403c87d50f5a16c42e38937124a0e1c494804f121101560a8853512723cdc3ea87ad00aa461c49d405582a220d402a40e7847625ba01ac035124903963878150806b198c3ed86b3124e106c01a85fe81c30a0448e40db8b3e005a06cc3430081035e5238a4b14923bec52640cf8c4a18b422887c2818b11cc68e40ab92922552053c2e10afd010e32c8042800b1a74002866512c50296580840b20ed010e18b836f0659001600280a50142010c0d58b0d04f609dc7918c1d1c6d010e26d827b1269001605384d107a61a64021860905962bfc30781ed1bca140c8f98b8f064a44240208ff7000a0002021c0ab079e029c05b821f1e46028484b83fd04ee10bc60e8503008502de14d80a1015b09ec79140ab814e0f3c013801b05d22ccc6f28b0304ee026c65540a784fe09d41fa84d5014a026c22990bd0085029658683f904ee307203bc5c700ed02463f9855a80e332cc2db406f94b2017e02f809102a1017e4f6806b00e216b433187d50efa01041708abd00be2ac40378a9312fe2cb41408add15024814625407180be2ac403789ed0d2e2b742d6804105c23cb405d8aa30faa1eb48cb8acf0a7a324c35483d1166d017e4bf8a5900be2af40358a9300de2cdc0d284fb043e0c0c51a8aa309fa2b74624811b1f7a43ba02fc05f00d62a4c54086630faa1db403886f3154501c652c897f19de198c3ee879500be2a048658a6e80bf017c0388bc300dd017e038806f14b2148c02f407180de29644bf80238502010417080230bbd01be038806b15262b1c33187d50f5a29fc54081510a6a25fc2da89ec80d725fc4f6806b158e2cdc037865b046a08dc66680a514b20b8400c869f0a822152052c04104fe2962035c06b150201bc55e80a51546128c49b86630fba1e547e38a6e814b01ac54080a5070a29ba052c63700f22964048c27f13d901e6233815080df01bc5588079014a1a5c56e80ab0672024405387ff09be0e5c6138a590a3225fa048c44d01224492053c69715ba3cb43e98eb50faa1eb403c8b3700de2ac456780a70b860e5c26f8a59112e25fa053c0a721b242f482e8150814f425c1e184d111a2029c0a840ab8d2e2b740378ab100f22cdc84b83530fce) (ReplayFast.packedGroup 6 0x38c7da808f0b72048c2d3412f975e1aac58c927d064e09d2087c49f0942043a091c777075225ca047c08f0656108208ec053001e0d4424f84a30156112c86280e30942014c007832b0d3e03dc523811d15da1e4446f804f15d61cd429987d50f3646dc1f8411d9c7a316c1dc8e430c1a391a071c1851ebe038c0df40ab894202aa08ac04114b502ae24f80ab021f014c34f40ab9206049409684a3001e02ac16691091f9e0c8c34c869d0c12183c08a8041108e09f408785c0822b0c8c4dc82932529043e791837104fe0c9c1ea8a47036203045b48fcf08e902ae48181b7053604b409280a11e461a64251811d17ed014e34b812f0946014c0558295199502ae09780ab001e048c087812d024a3182029c12f09461a5c055800f0246043c2258053218a09f47918125168247b45b8885d16f60452029c0ab025e128c0078123021e112c236812d024a014c0508f22825f25ac091c27f01571a4c052c00f00821944007844b1302128c05287cd22ea43140b78223027502964c0869509461a5c007844b0656029473c86ab08fa0f6c730877108da393c17c82f1030a0da46c58ce11522318c23a868d090a399a052c981014a02ac34a86970ca2112c4228433222e2ebc2ea81250d4206c419a8ae281571a5434b880d014b260434a84a30d2e003c355847d07b60cac6dd80ab03f22afa050c21f053501265d8898080730c945688a91139200e457c400f8cb2003c225822303b208aa007c4a31206076425080a10246112c052800f003a007c0248bc1217e153c097858b02d504be007801d024607640248bc1053609dc022812d093e02942508659093a2e440bc83fd04260e640fb400f814a076425080a1024619642258209093e470c097817d1e823c8c2a7812517a2003c94e86870d3d003e32c844b0142470c09181d91e82153c2c585711e46127c250846f065a08340078613041505f605091c3014a12840b5c32d164d04be05091c3014a04bc1b68b26825f02848e18547230102960be81570246196422580a502d61e4c657812e82d745ec14840a582fa07b40ab80a5025e012414d849f02b21284091848902d625bc0fd857b15fe1a7a0fdc831086607f20b5c049053605642978b08814b02848e1815703b2048c32c844b060e3e3c05391f3014a45ec246902118fa00fc2c88b5902d62e620bec1ed093e055c25080a102461964225812d091a470c0fd8215053645ec8c0832d02fa00c401042158412014c1968215066e0a54188875113a2269a10ac9d1148d07de570869e83db07b4096815703b21284050844b03f6169a0f6c4a1024607b45e78caf12de26020f6c4890f2607642508123106216aa0ecc4a303da112c23686590142112c24c849102ae470c2a18a270a82128408e8cd116e9047607b812f009a0472055ce2101563982050c4a10c5607642ad8c3d0142127c17282e305c2048c10d85a905660ea40fb83db0d3e1404928821484370764315855b05c2085e34a81ef81b625aa0ecc4a10142127c17282e305c218ac09186590896089c251846d183631340ec832d042e086c45589d123024a544d341d98142089c0f784a305c60b94225846d025a3c8c60d82e1091a0ea42d3832d128a248a050c2e505c60b8409180a103b1089e225822705c608ae842823e844f0b8409182e308960a4423640a18142128c4818f23025e0dc458c41d9894607bc17282e305c218ac091844b0142240c791812f17aa2ebc1e781d88437169c3008268842f10cc2d5865d1382086c10b40a188960284236804d1781086e42185bb1b65085e2d083a2842b0b8c1728f230752089c451892083df127c25182e1024607bc064878e83df0844061878e83db1284196412382460b8417182e51206085410b81ed1e46127c1b884a103de06147da8fb70d4907be0f7821502460b8c17281ed12063c8c1b884a3025e112c1ea81d9052e06fa0f7c44b042a048c172890305c607b47918371094604bc25083d503b2127c10b8209065a0b840be829b012e10d4352417d852a06fc0be849683db128c10a812305c60b943158f2317aa0ea424f85c11206085c32c844b0942086c0f684f7045616844e081ef04120cb42dc422b8c5621920f7c2e5189907b6091862b05c60b944818215042e170424f8f23025e086c5ea844b090a123425082790cb203dc3048601189a0b94097820910922c9402982f103de0c2c17d81ec8437181c2194217864e3c8c2518b1904310856481812305c204b44b5421392de183c1068213065a36fa0ecc2e505c2076457d81b0841340545a58f5e83fb11f473441238942128c091849f11f507b68a085b9134d048e8e189170246128c24f84a10a9614fc2a68f23009a0114096820d0b4e07b2091c123122e128406a41ed865a460494a8ac4801f128400d80290946127c106884b02ae0b94225865901aa0cb410487b911fa43a4640800f0ae207b44b782131b7d07b60f6884b03f903560ab82e5004e196406a929c8427265c487420b9cd2319c6b28dbf079a3972104c45705ca162c47e41fd8536026c58141f78a822f520f2c34712d5077650a90e883af0a044b541d3838625aa0e8c27b0049073e63d8e1504d638ca0e6c0c30875071e13d82d316a106460c781911cf227120e2c2c7144106f64ae841912bd06e68c881508367161c5fb41ad858e)) (q (ReplayFast.packedGroup 6 0x20e87a810918a1017602e8fba80172144005827f10b5002e00580ad02a23844856400b82a202b4708800b010605bc4414083810621c443d8f0110d9020e04388ce8017020c005887102d61f543d6875d015a021441a88570d2e23ac8578833050222da042c695010e233c47f4083801621c405688f7106a1a5447c400b82d61f54005886d015a010404180b1189602b402082e1224a10f43be8085010e02cc26f84cf0996219a09dc27b199902ce05680410f5a3a5c2e190bb10ed02c605680410cb602c4892832d015a010460490aa816314f405680410ca6196c04382e305ca30243c792510d2e032415588851cae1a441968f0f027614047784083815a01041a58347015a3d7459b400b815a01040aa800b068e2274058912501662cdc228808281671a5c30280ac816302b40aa865b030e2b52005c0ad02d61f54020800b05c2061c058889c801705ac3ea800b10da02c63be869510f602b40be88370d2e489c001882b10b6008c838400b815a0104005814d10da449459b8083889e0f44428400b815a01040aa865b24d609640058697089a449c5bc400b815a0104329922f02ca19dc056804105da002c05880b3010e020c0cf8ce719760d043988144833f02b40428fbd0d2e2cdc47388db214e23220c3c0ad008218b417087f712d505560b587d5015a01043298155033e0b841a3836f0d2a128c0c3850116521bf474b419f815a01040aa816b0faa227425180ad008214f432981870a022ca45d9855b0aea094c84e41878efa05f6042808710c6427c433416f815a021c70c416b8cc602b6415887f0d3602b208bc62f066e408408b845c827739046dc835f1c4d02b6428885b027605ac349816f0a1602b20b7c699018220a2056c0ad027605ac349869916320214041816f198a2ebc0e0827f04ee2e647788caf198e330441f817d06ae42dc7a98cbf17f232dc33c847311a905f6794907e82df04ec0b58b1904fe0cd43fe8667204105ae09d80ad010e020c0b58a6d066609fc0ce8ce70d321a4c041808717fe142c67a8cf30cf205f4482416b827609fc1ed413b815a216c0d2827f02d61a4c09d416b84ee05ac87781a514da06fc13b82031d320f620b5c1a5037e1a4c101813b02d607845738f39019505ae0d281bf21de383c26b91390c5a0a6c1578336827712840df87ff03c2251a056c6930d3205ac05180ad027605f40b78a51010e020c0da875b036d05f6042808711ea238c45d817d215e12843ad8861118505be0b580ad0276028c001827f010e06c44598be3116d04ee042808711de241447088a1219a13943c087830f521fc4479889523e609fc19c8297193e19fc8b18870815b05ac051816f027602b445c890514de10640c38339067a22548f988a0830f028c09d8097013a02146c88297052a0ad40c38bb91031061e0f681870bd502b604e80a3015a028c0cf841d1131067e0428d8b0ce2366209dce4508722dfa056c27f1032336477f84df015a116483f8883010e04ec45b88870c7e0cf4623413ba15e04ec3ad8bfd112505be0b5809d0146021c47788f502de294413f88191dfe23ac26685c721b641fc3d4888f0fde19f20b7c4db08b611640568a5082d71a4c34c816b02de0694528819f034607ec0d280a303ed07ee04b809d108e23042e0416f8d321a4c0518087010605bc52881b50eb622840dbc3ed113106d644d877b010a021c866888282df09fc0b741b1810a021c04183ed02761d6c87188dc82df1a643498085010e05bc47588ef11ea236486d85c70f660d243c188c7213e1284545416f814602140438083036205bc25081b5120a238c46183ed2166427a0dac1b511ba04ec47041b5834202740428087219a1e043af87a9052e42bc2358c9e82df05f40b7887a82fb02140438083120a238c46a83ed21663ec20b7c08701060fb409d875b0ef622c20b5c29702d609fc528816b02de1a4c39286991c8a06d40db854b06e22e640fd88ed2302169410e817c83f719bc69b41b782d606d404e827d0b7e3c8c75e866882df19bc85a416b8d261c9434c81b7014607ec0d881ed0362021c041819d034a0f7483a88d70d8605ac3ad90af07de2a4c1c488f882d71dec3c5816b02de22c20fdc08711d623bc47a90db0f521fbc8688a51111e069432682e1194d07de0d881ed9142227c09d88828363021c45c88bb116e2f8c45981a5113105f612889a682f317d44db416fa15a236a0b5c085010e427c75488bc8277021c04190e707d904c632d8bb10082038c09d816b1762038c008813113ee283431c83850cbe0bbc3ed8a1f0d66013c5108a110bfe0b1c4cf413182d6038c4eb85510c7204c414689c1187e283a098c4df17620104098816f148e149c507416f8cbe1f543ed87dd0f361d743a78795077627c2098c55113821a5433187db026227b20b5c01113ba2ec407180410cb604ee0248d31025f1144226844f04fa09fc3f18f228247292413f89dc821f18dc79e8e4a81c7004402080e3021e09fc524411d8bd6322c016410f808229fc63740e393be29fc4ee40ab8bee30c428a409f87ea0ff404f83268093003c024808f889611b408e827f094602ac22590c5024a047408784a101ee02b4015812f093e038c0078041027606fc04b8123086a023a091c04114e2048c21a832b127904ee0208a7101ee02b4015812f0656) (q (ReplayFast.packedGroup 6 0x6c6192804102fb05f400041af84ee032a0d1c27f042d067e42c817a8323001401f8275204237948c991de82fb05f44b0418796ae26020becad10496261a0bdc59f166e30344c0416f94ea05448c68a8882db09ec29e82e10046040c4404039808200e20b4c44f2015043e34e801281db196c01180ed000a004a076c02313ce277c4f0810f13b903967a18d6908b901f632d80ed00f902e6294847480eb1ba41e8402380462cdc32b86630fa61dd43ed871b00ea3c040b780b901ca27c41688c0300de08bc31989e113b626740b682c7048e13c423c82730ade09141da851d039d039629e8c3d046a0a0409e80e517c902e6780806f00ea02e459f9227137502e60bd80b902d205420bdcf0100de27744ed841b244e26720b4c02302de14f459b865b04fe12b42ad832d1f1a1e8c29486a48173008c780806f0cc61f4c75a87db0d661f543d691b10172326c0b440b993ba02e44ed416f80ea196c78a407580ea1a54037407580ea008c59b86570cc61f6c359865b0d2e000c838817b02de198c3ee87950fb61acc0f280aa82f727740d6899c82df08d46668d3080eb1a5c0118b370cae000c03a8f9902dd01d64f0807502d905be29e8c3d199a2f946cb816a82db330c4f1416b83ae27620a7cf8d0abd008e0118604822f29240d689a48057178c29e82e1068e053c89240238a7a195c33187d50eda196c34e869700460ce440a811700561e8c0b6816f060205aa0b6c6630faa1db434e869700460ce408b802b04fe035a015c02b00dd045e34e8697004601bc19c8117050205b40a88c41130505b61408872822f1a5c01183390d3a205408b853d0cae05b43d1816f9d7627c20b6c06f240e054208bc02306021a7440a865b0a7a195c08b816b81da239208bc30106221a7432d8281051e045c00388ed21060a6a08bc4b70a5a0652015c1511882045a011c697004627c4011802b12c6177c4ec402b8d3a01bc33187d31d6a1f543be89e302d62782011c0230d3a01bc34b86630fa63ad43ea877d0eda00ac08b816d14ee05ac53c416d8cc61f543b68697004600ac08b869d00de1f4c75a877d02da2a1c54c8f7b14c505b60b58a891df629920b5c4f122de268c2c68ea6822f2a9c54b8a851df629ca015c53d0206008c32b802b0cc61f543b680d6804714f432b81170046040c140896b00570b8459c802b1325008e08b89630046276208bc697022e05ac4f889e109e2278a0b5c69d00de0a044c1816982aa13c44d584c902a209fc5264155935a13240a6c151028b09fc52741178d3a01bc34b86630fa61dd43ed871b0faa1db432d8117154e2a5c4dd8a730c6e2d3c77e83b50f3a08bc08fc2c704e5045e34e806f0a7a195c33187d31d6a46c41cb81510b864364566825b04b2045c43986630fa63ad48d8815117b60a2208bc28105120b8408b41078cb6004a081c237166d002e0058f70817b002c05e40fd80161c7a03ec2e110d6449429e865700fa15749048bc9020d01f659b89db0cae0b441708317067221ac892853d00fa3aec07887cf0efd03c651582c7134101f67a182e10daa124c577814902ee01f44b18025241a12b422e40ed8afa27bc16889db01fa03c407640fd8b562cdc4f740f18afa0964122822f1f72001c11c8bf100962f6408f80f1028a11d407e8102828b15f423a814513520654188835f1c7d051632b82e1028903c62be84750cae0b8417683b501e20c446ad908d02d226a408181458a56064208fc6630fb61c6c138899c81fb05b408489a881e311d418c8e3d0da20d7c4d440ed800e1dfa075c4b9001e12ea068ce5319ee3972066d0711df103161ce80b3870a3232057c0ef1eee1e72046c67700b1022e34d800280b31a4c55a4045863e05d40bd81c2807b1a5c098403b883a489a017c48d20250026004818b008a00240b280eb1b7e03b471680cd11da33948a78d2116221b2c36686e11ee61c1c1af8e470302359407d908d07962bcc08f82ed0a2211bc22f87df0d2612ca004c009008a03ac6df80ed1c5a030c4768ce500fe3e348df847f003a007c6f88d2108de0eb458d85630d9600ec7b9800115e609746b2830f0926162a004c04501d636fc0768e2d01de39a406688ed19ca397402c8401011601fc0178e53103a32d401e8925134e002416181f28117002c022816501de39a4200805901d636fc0768e2d019a23b467281810316359469081c9011639b48468b1106be0bb43638e470f2e23c41518e708117072428980c4808b23b467280811db20114690808d1cda022c72e80f10d96063c5888dbe811702347368ed9008a348400f808111da33940c0818f1aca207c6df8ee501a2059423784a715e6347437385130d9239a40458470811b3b6400f80af01023b64022808d016639a40c78c071755023676c801f011a02be8158e5c811b3b64729802f003602044768ce506ce063c6df80d1011a363c0f381af015e12f4732840707ce1a0c1e3408d801623b467280811db2007472980451a4202cc734818f1b7e03441b38f771be200bc07e8181175635941f08bad011a0bb43638cd522da391c896800081e305947b9818101e23592059c00b1ca60d9c02c8ed9008a34847bb8df1005e02044768ce507d240dc1d986cb134e1cf41c781811aca08c407d86a68163195490440ad83f22a2a043d1cb23190216153866d15a1) (ReplayFast.packedGroup 6 0x1eb43cd802b12ea013c6768a8924f629e20aac14d0b5a00ac4ba868113fd05360a689e281d7028c13c80d90d3a03aa0a2c27f007100ae0158155156100ae0bf8ab312ea278c0a28041156a00ac3f980be82ab2acc0aa89e282ff278c55981450cc61f543d6879b12ea29940a88aab0a6a214c2da8a7882fb37f40624145828a278a0bac2e106860cdc142819d019505be1c380c482d70b842c040c7988a14fc2258a29018d04ae13e832681cf25bc11786630faa1e6c0738979232209fc4be40f5889a003c2368f9902d6150409580f482d70b84892886482730b84329813b0c5d00b61a382e10d2e15b419b802d1f75041603b810481b7021c8c140c5818a1a6c0628693018a04e46e980da827329a40628a73000625b434c8a6f148e276c13f815100ee2e9452f411589ca045207fca1b0ff9036e53580ff14e6269c09c8a6f01b6276a09cc6990189045622087aa81ff1a4c06240db8b960b1c523827f1d6e0542062c0c5148e09fc4ed40c581b603144b640db81b615444fa40c594e2036c33187d50f5a054429a8a470a6e29c406d86630faa1eb40a8919714d61e6c8dd86330fb61acc52f80c51cd6013c53740db82a225b45238a7101b603fc53480390082047408a8a72823b2cdc11b8235003e02fc2a08018822b29c406d80ff14d200e453782811e5a1f6c3598e63019b033400140ff92ca27e206dca7102a21a745378697134e132453940998b8e026206cc129190d02fe081801f0ca6014c59b8023046a16a45728587143102de2d4809081331ebc322403b81b6415c06c401f8056026400f803b0cc61f543cd8c0f12f9007e00f80be807700ac4b8401f8132010401d865b003e02dc1a382e12302010a05bc02b12d5007e34b809917c200ac0be80990d2a010401d896b068e0b840ea8c4b23022bd413d80a702fe0c7c0d581750c9e25344b7801f038e02da05fc02b12f10266015888c808b14fc32d8864807700ac446803b00561a5c0208be102da25aa01dc02b12f200ac4b886630faa46bc4e0402da1ea322c67f8b22805700ac34b8695005a03fc020865b002600ec48c8045034202647dd846a8133152487a8e791915011602089190cb6004c02283030a91011632d80131f762cda01dc02b0d2a00b407f865b00262cdc7a18d690076069410f83031e4500ee0158695005a03fc32d8013064a010488480010272275c4f4824b133900b601580e314a600ec015817d0d2e2764020853f02062cdc11a802d13261a1428082eb21b21a8c6128c3480770114015804113b20a0413e803b04ba04e434b86950cb6026431c86610fb61acc001811702a502665cb86610fb6290452489a50d6606b400140458056038c529403b8056010413c89d880571a5401d865b008a09fc009803b0d2e33fc56b827f18960b841a3865b02fa14fc14c8099166e00ac8b9804301c9026617082e7068e05f42b680cb013202fc50d820118462c5a022c04502d6292c0228697022a08bc33187db0d6627641de8a58822b198c3ea879b0006294c4ec855501460bd2022ca490d2e0114001803b02fa198c3ee87950fb61acc52c841d116a4a143e880ab09be07c415f834b069a454410f8297023a4742022cb37033d00ee34a811517120a04022869700062964524803b134901161a3811517122cdc11a81870d2e05f4170816d03aa33fc14b825f008904565c486630fba1e543ed86b30faa1df434b817d0d2a064c1a38c4b15ae065c08a816f13862adc055841d14f905be33187d50f5a1a5c0d381510a6a05ba0d3c6630faa1eb43be800302a229fc53c86452292170c26f909d2415045634b8b890d2a064c56b83470cc61f743ca87db0d661f544e08115034e2a4c3b6879b246a46f45db41a782fa46bc0d38a8a822b1a5c5c486950326270456b83470cc61f743ca87db0d661f540be811500de069e20f80aa833f294c5258a7f1491061e34b818717c1064e52c86630fb61acc5258a5314fe0dec11783bd1491061e32d869701d500260c9800882fb1a5c3238c2082f7234c4d341698ab20a3a08acba702822a2a06cc039022902c607b807592d600e601c80db102a460201cc69d01b61a5401c80750a0e001434e90e11c722f7a03ac0db0d3200e434a84850162005c0c3403981b601d401c855b0a8214f406c83d1075a320206cc0db0ac100e606d88ad00722054130403981b600e42b040858dba35ca01cc0db0082205411b8275115a0a5c34c832515a203641e8808523c200e430383ad102d036606d858680eb036c03a855a810b06ac60940758c46150403a8b3d0a7a18a413b82ad010a1a644c040858082029c2188b3680eb18ac29e86230c5209d434a80db115a1a7436b922b0d32135406c8aff0c2a02141a180e9053600c403a40858082021206cc6d701820d1406c80859d56021206dc69500c307bc34e817b02d2036c1708559046e08d444080610346167c34e88310965036e0d1859901b646042cf80410b320c940be41698b32036c8c081a30b3e06c40d3859902f6156411b823505c222041d7819f03460f6c34e859f066601d611a84b3097233340b4840f00e9069e0bd859f046a036c8f981a701820bfc11b855905c2220434e89990965069e2cc819f02f608d406d91810346156411b859f0d3a3f8c0d78b6907b600e41a282e1034e029c440898d07a1)))) (q (q (ReplayFast.packedGroup 6 0x444b786630fae15440cf82e104fe03ac0018151026229fc09a8f9d005504d633187d50f5a177c41d83390d722a1a098c7dd0f2a1f4c75a87d50f5a29d45968189005620ec53b40eb803e2e82050d19112f900460088131024625aa008c13100ca1544008869d18d609e455d804d1f81004603281310022198c3ea865b0006028433b869f04fe03ac5258e13028210f40158bbf035103ae032865b01d5028603281310022198c3ea865b175200ac0a080a10d3e03ac54b40a18006019405181310aa2007c13f86950fc601bc63580c5047e440415f80a0826304c40a8866300ca04d403780030faa1e6c0dc822f0f5a031488082bf0536026c85083c3234d04d634a81310022198c3ea87ad02a2019429a85b5026a00144b541358cb6000c331802b12d60b844c18b53165a21f4272865712e20ce416f816b087a063419641318cc61f543d6815100ca14d42da87db0cb604c434e815282631a5c359824d1305048e13f80648243135401540ff8ffe00aa07dc01d051101ee03d817480cb01942a8865b021d0196032801f13e2258c4ef89d9026227945f0866305c229fc596802b161e2772032c96313b2154401e80fb17c2019422590bf0a9a152c64240fb92c62764689802b0d2e03ea032c13112c627644f080ff00ca00aa07fc9e50262276407d8e8f214d03ee4f88f2d01f6258c4ec813113ca009433182e110fa139405d833905be278419b843d0cb2068486288c481f727642a8849f13c202ec170803c806300c40dd40e58322064a06ec41d1896065c62a802b15ae25e206cc65302720d1c3f980a6816f0b8409d91248157394472684c11b11024e453803481230b8401280a30d3e194c56b80fe81071eec114815c801718a4049400780c603141df83950302062c003901116b9001e00380011db60594259846f202236ec7148d6101ba0a7c07d81c90016103428a8d1c80e70e0c9144037808201cc01b803b84fe269201bc083018a00ec05980730082196c02e832b0cc61f6c38d809100da00da048cf8d045e03146338273097616a405c85290aea318c2fa8c688107196c01d815280e700ec33187db016608bc38d80c5123a01cc4ce405d80ba2ec2030d1dd10e90176059803b007a196c062805d0082020c25684a3025210cc82b813d01ae01847dd4083807a010429f805d016600ec32d80c50656020c21990570de2198c09291bf0fb61f7423a86b30f2a035c24084950916088417581530006033434f92970155020e059821f007a127c020905701ae196c19580b3018a020c57280470171020e04180b3210a08e2041c03d008200ec32d80c5011e306c194808320ae052405c4083811e12e202ec03d016600ec32d80b718060c9432d803d007602cc02080e501220a040628d69021601747a1812108ea211421d8e791c8a030c06c808323a212e458a8b8c82431e8c1d5844b02690396062849f095a01ec196914d0a52206a06bc7a3075d02ce59b803c807700ec0204061808e048201dc03d20ae00ec00f8061193100ee01e865b018a00ec0598599008214fc59b8f43075a035c07291d31f7503967a190f31f76011c0728121864a11d2072c60307ae436206bc03d01662cdc7de8c38816700f482b8040807700f432d803a80d70b1c509403d811a04c40628bb10cb600f40358011028e3cb43ea876d01660e1c619923501ca00aa059c03d1466196c062808d00d6051c01e80110656007c098833d016629d471e83510fbe1a7402f84370836393a035c03d011a01ac01e8041011a2ec40628123024e048400881471e5a1f543b680b305de09f413f8a5501ae0bac4654147811a004401e801f018a051c6168afc828f007c31c8a850aa62a5a091c13117620814020806b222e070c04481470c7205342a98122829b04c434e86390cbe1f543ae80b314ea340c5494147985a28ca035c9d70c7200444ee855313bd00f601e808d0022048c020403d818a023401e81471e5a1f543cd87db0d661d740988385236e14c4020869d16e601aa01ec03d0119051e020813394ba09fc4f840e58d2e0cac25b84fb06a228ec71e40d3a1e600aa046c04113ce022e13f8a5280ef306c600407188ea031202cce5b08fe3192015c08b011a2a64062802b00ee28dc25884af00062a240388058811700ac045808d00ee28dc01a802b0a221a4c069408d8056016401584a9005600d434d80c50056000c0fc86991562107c03b8a370a361e344f18eb5028e293a03bc02b0d3201dc555802b011a374c556408d956202344d682c70b8a17e43df87ad1d3d023604682e1149d02365588151018a00ac046869b0006107c1908077155614fc326862f12ea313c2578dd3155a46040cd8f3b153203941cd828108663962046cab102a2031403b8aab12ea00d4627822f135a0b1c03682730e3a1f244f182811bfa29e203bc02b244626b4015808d156a053456187bf0f7a1e6c75a8a4f033a000c38b8a99026600ac0468ab512ea054401280772376023c0aa8a78833b1a6c015414d8056023455a85c7029904ce13f89e281a72ad419e8a9901a604ca0bfc5c702a105561c48a888057055455a869500550556527802b02aa05342d6803902fd064e051827705c23c4466480a1033a0d14409417f9566198c3ea87ad029a465c0bf8aac830f0d74872417f9556053455986630faa) (ReplayFast.packedGroup 6 0x15145d9802b250e007c88686570c5e10f433187d50eda001c007803704fe008c05183750236000c78f8cfd1715008e00f87d31d6a1f543be800f004500de01d800b000e003c529807b12f100b601d8545000e4a1c5d986570c5e10f432d802d021e003c50e402d80761514015801f0cc6001c0078cfd1449002e005800700bd002e01d8545250e002a011c99b16de000a005c03b04fe067c003c03b0a8a196c78080070046195c622800b0d2e00b459b8041140218bc5d983d121c22c7c7dd803701f601f4253832c8083001c011803b0016151402091c50752129c062865b029e0cb405c404185c2040c4ec402d801600b459b804b235500de2a285e504b60bda016c65b0076001c011800b188a151401682e3238a0c9c656402da0ae311401b86570a8a18bc2538a15065a174a005c03b20ae00ec00380230a8a2cdc0058237005a2df45d9402d805a2cdc0058047046e007401d80070046195c780854500562c7c02090bf056e2732020c433018a198c3ea876d00220b4435a8a171ef601aa005c02d166e00ec0038f011f762cdc01180c50cc61f743ca87d50efa31142a2865b03b208d41e8800300160ea45ea814b1e8e0f0c01584df20ce432c4c48514805b00ec0038023188a15140168103008215d413e8c451e460c9c5ea40418256436201bc57704b2176a016c03b000e008c024801f0cae3c04016807d11ca2f5c79d90ed0c5a3c32016c65b065a00dc01d80070046311401682e105c6027c4b5402d800e008c01688e500820ad41b7402d800e196c01689628083454459b40378076313c01d800700463114780880d087603a401b80c30a8a01048a882e10929010601d80070046012400f8f01188a203421d80e9006e042c767802b045e010406188450cb6104c33187db0e3600447a3862d17020144122826f01e245dc0e240518076001c0118049003e151417b85c30cb60dbc19c835506a600b44c140498306031a020c03b000e008c6228f01101a10ec07480370186196c0578011003e01f44729151117d00de2a2829b18a60f42003cf010076004432d91090166031402e8037003e010433187db0fba1d3c3ca83250006054c20f851b03e2001c0248433178600ac7d18132809343040288264808300ec05980111e0200dc062865b064a415c33187db0e36054c11784a701ae02e4031811e807700ec32d804901ee00ec020804900ea2f8201dc03b1e360106032804900760104033806f02da2972037c03b00ca1a7433187d50f5a2b6456e8e9f15a5019e032803b13e1019634e806500210126027803b001e2b2c008804900cb01bc264815080931a74024405f801e279a024c04100760194024805f00ce198c17087d31d6a024403c802b0bbe069419c90df165d02460078aca80f31f5c00784e501763cd42628079011e2d841e28b9c80f32e141e28b5a80cf010417080e480cb003c652405f801e2ada01dc03b0d2e000a01dc0410cc61f6c359801f0cb600ec029805f00461a540328067022e2962033c0f52302036202fc03b0d2a013c00f80530a220104007865b14a62a7403780dd012229f2027c00f12f101260078a52807714445f04011933a00ec00889a50092017c288865b0072013c02e80b72302019c4ea8653068e047407a80a680cf013c02e86630fb61acc4d28011016e031401c89b700be14ec4d9404f8092007c4dd40498092269413f81510c663cb43e98eb5009226940088039009e26da024c9a500be14440248067005619944ac406780be139402489a50a223cb48bb87e7072e1f543ee8413080a0ce4154877d0f2a43e406f81cb07ea0f0c26184c70892066437d80bd059e2092024c011166e26944ad80490056019c0624049834a0122033c05f0022144432d8fa322ee26dc07b81bc80cb196c3ce8c03018a008c1d785a901a207d4196405f935e1a744db899d0d2e269413f86630fa63ad44dd81510c66013e30d910280930c0c7dd402d805a019a008c9b1001f019400788730cc61f543cd8011001e25bc11780a0801f01243318079001e11340158065025e1f543d68377231a0542007c551007a01e4236865b0022013c4b7807902520cb4007869d0a52031460d83990b71003e032804f002225bc03c865b001e34c2027c6630faa1e6c024822f0aae0e14062404981d6004403c865b00ca012402781230082198c3ea87db0fae1e6c3be805f23220264117896f150a312c56b8197005637242e18e9709be3c8453b405f82460542027c04f00221a5402f404f809e0044542404f81d6038c00880790cb6019402481231e5a1f743ca804f16ca2db40c38130809f010479687d50f5a19dc00880790aa2196c0328049027204ec3f3813509be465c85e80e7009e081a09dc01100f2196c0328049008204e479687d50f5a1df43cd833923e6065c09d9191232e1914117867912de013c0d28a9f1e4200aa09dcb6316d63ec4015918b131d04e633b8139067210ac8f941398fce137c13a413596c61ae45b5413196ca1ae45b640e38d3a01ba03cc0e3026229fc03c812301d700445244079802203ac331801f026201e43eb815100be0264542405f80be292203cc6630faa1e6c1208617071201e2098c0eb1526292c0918151003e198c3ea87ad06b22a5a075c6630faa1e6c075822f232201940088551168e067a075c69d00ca)) (q (ReplayFast.packedGroup 6 0x19672e9141101a00e2030c0ad1215017e34c801680bb1a6c00b4055801200145ef805380120482028c0c90a19013e05580371099012e1908c670096397401f8e5280971a6419084a90d3600f473480371ca500f60308432807300e463340239c7a00fc71f400f9b323a742608e9a800b128400784a1011e00f42508004802f005c002c0050045012664a891b182d011e3ef843a807300e4734404587820312021c3b30189010620a80c4807f0ed40624039876e031201bc3b9018900b603680c48057107c062401f8736031200cc4d90055005626e802a80270f540154011834a00aa005c44b019d001e1728c90800b003c002800b0d2e0044022801304fe05441409175000e007c21f80c48023003c015801100261104005827f02a20a0400387a101890046002869502a6002c34b8003018a107c13f80a5003e138422386b107862c64007400b80160044001400b800a1a540a9801904fe0544288841d0016029400f800f23ca010a005c00504fe054400980150eda002c0079175005631e40624015800a1a540a9802d0f7e05f2008c6970009002e00f80131df60312002c00b000a054a005c0150022002c003801704fe00dc0a840158032002c00380470189002e00880390032005c0028153007e14f413f81510016010400a82e1016e004c024802b1766007c06282251df501261e280c5233a1d8403940418c7e054c00c80c508360cf427a4005802e09fc002403f8082005c008827f02a2172c2f9802d1d6d00e6140800e806f04140074005801e001401f88cd00561a5434e80370026074400181510072001c29a801119fe012400a863f067a04541c582d9032e204a024c005007e233401586950d3a00dc009800302a200e40038535002247cc0c9819701b6006201fc0050d3a07440a88039000e14d434a8011078600fc13a837906e2137c3928f31066e47cc020862719fe0054685863f1489011e20d8011070a138c0a8827f002d011634a804500a609ec5bc40459f4a026c21d8e36807703840624031844608aa00ec4190189001600e829506660014022401d801e00740158333000a011c0df401d84fe00c401c80c504f60014007800702a2007414d808900760062018c333000a00c2023c27f06660ad404b8bb9165d01160df800e807714d41e2918d070a4352018cbaf001d007614b823f009a00c2002c017000a0cb4002801d066644c4007401d8d3a001400781df012e486a002c017001e0ad4022869d03be080c108869504fe0cbc3ef8145000a011c00e8ecd17ea083c5d9401d82a209d4325802b000e031401d8e4d1ca212fc1e287a10039011e13f819121f5011615a81df01e6032a01bc00f000b023c01b8017000a141c13a8b18806f023c0a880b1000e14d42eb80368087175c0154037806e00ac0a88043010e0062003c0071591010e00380548083001c568403d800e282201dc00705b500de00382a6805b001c5474023800e27ba00fc007154900760038b5e8033001c5414017800e296a00ac0071485004e0038a948023001c56f400f800e2602005c00715be05fc0a94009889a00aa003c0130cc61f6c359800f002200b414080090016001c5248a5500462972009c00f005a002432d801702a5003e007800b14a5004600589d88013002c4ec801f00ba196c016803b0d2e007c02984b90012049c04e8279190d002601d802d003e1a5400980070cb616a4329869700a6004425c8009025200540979032802b46043a8829502e1004e32d853f017d002e01d800b0d2a001c32d827f008a004a005c03b04fe00dc01e82e10cb6001c005862323020054021923f15e1005601b803d000e00b401d800b0a9a46042a586290cb6004c34e823b0b4e004488c8015108e00640b980d5096d002e016803b006e00f432d801305c2001c005801b230200742e185dd008205d419c80c1012a010c7878127190d007601b803d05c2001c016800b230200ec32d80130d3a08ec33187d50efa169c008800f0b820f0c87e80150ede0cdc021802b23be20f40cb866d21722e6a00ac01d22320c4c3578f190ea1002e016803b006e00f432d80130d3a198c3ea877d05c2003c02385c107860a1c44080492232012c5a68f23096e002c00a404b806e00f4170865b000e169c016803b001e28c4810923d107a0c1473640498ede0cdc015883d1809011e016803b006e00f432d80130d3a0b8400785c300820ce43b78b17140220f41cb89f08083003c1a98a24806f00b4003803b0cb614fc00b8864805b013c4b180070076196c01681a30b5100b601d9057009d008e1f580c480170f0c1e9802b107a2982003c007001e023400582e1008d002e0038041020e008c020800b000e00ec34e86570a8a18bc92c8695078610f433187d50efa003c01b8bed005900de32b85450c5e1a5421e8663006e03b442f402380761514020800b0cae18bc33187d50efa001c32d804b00922fb40118013005610f437192588093012c005803b0a8a195c317843d0cc61f543be8007001e007c02485d924b21fac1e1802d805a00aa025c69d009301040038106808f003c0038a52808300ec003800f011500de3ee87950fa63ad43ea877d001e00ac41e84c30786496484485c312022ef45bb88b5179500b641e84c28047001c01d800f0cb620f434a85ab170d002e01d800b005a) (q (ReplayFast.packedGroup 6 0x3625a8001039a211404e8083015e0d54005c2e123020c6a004c01300be002400184b5001a00ac04383af021210cc42281cd0bde020c286867b002a002c48885cb1219002e000809d0fe6305414091731e86002c93090c5238900566db8dbd08e6351a006c4b500060024009805f002a00645e681f9003e0ebc6db800d041a49e460a4019802a000c004805f09d607e400c89b6802b12d4001800900be254c4ab801f09d60ebc72d856717ea034c37680728013004c54d8aa700be2a7c25a801b03f200744db802d002a00242e185cf174614fc1d7814f230200ca004c07900020aec00480ff164202ac58087a6803b00ac2e58087021207342f78dc0803712d454f805f129600ac2e583af010e21140e685ef0a1a397c72a8e6f007e139403d8c68802700d400d8027173e2b040fc84b5137600b400a801d016e004a00ac4df17ba0052013c4b500020274013856700a200241568f2f0b09009e25a801b0002027400e802713962e5404a802d03f2002407f807b0166319c01881db041a22142d2884913c1009e00f80b709d6014c03d89cf21fa01aa00ec01d1b7a07e44e78b95005a007c02c401d811231941d7802d1cb6007c4e5401b953e2eec5e3895103f213ac4e98019805a00540448bdd18c900566de8c1f17ea0202000c05f0002005404780a1003221140ad80271ff60734883848d00ae097402a806523da256a00cc001002a123402b8070802b0154000805b002a0ebc00c8057014a019400d884502c6044403a8047223e42dc4de8e46803700541d780570071005600c805b014a015c04d801500ea006c2c885930a8a281401c401b8002016c00a911f014a015c00e904717d6003a00ac00100b6029488f805700362fac0b18845010e01c48098ee506e6013c00a401b80ae006c02d809b014a000488f80270222044c773862f00e215140e688128037016c04d80a500ae0004399801b039a008e97480708037006c00040198002006415c801b80ea1b7200cc05b014a015c0008069013600642b8857d003646e442280708037478c31780c90222058a00cc00100b605dc052911f00ae006c5f580670072003e809800f0031006e000805b00d2026c03a809700ae009c00d80290222044c6b9858b0c5e14f4729804b004501a6036800080b700040af802902c233a400d8027019201d4042896a80af02a4000401d800205dc0478ee50052019a006c0711cf200ea000c05d0006017c000805d00ae0034002808f003a0b1c0158087101a016a00ec05f003a01a44068e791a0227b2034c05f00d2007621980cd010d003602b800d00be000402e809f096a01fc21980bb010e00b400e802b16ca2bdc0a1807680ff000402e800d00ae027c02f807f13da03e4051910910ea031a03fc02b00fe021a04fd109013d02d6080828121ea3e4204fc05f00de027c04380cd03fe1aac1688041117d027e406804100aa450203fc05d00be203402b82c700b701547164057801a017c04d805d136e00ac04381cd00ae023c02a8075007a442481e859080af017c02e8035136e00ac04391a11cf2013602a894480870154633400d80ba017c0068043135d003602e8075008626dc0158087008e0734131805500ba203400681091639010e006805d2212015494a806503660eb2006c00d000201060c5818f11da070a006cc1b000301740068005012e0834065804d08fe40542b280811f1a01fc8d0807b0172016c06180c10036021c8fd80b50be61a54131894f0fbe00044c2804300ae01046938739054a099c07e404d8196003404b805d041a001405e80c304c60ebc02f80cf018a01c401d880d120e22fc8a0804d0ab2027c90b40cf801a025c02e820d012502f602f80cb00ba003404b820d0126025c0028219076202f2065c00d012e0174106805f221201bc05c80cb018a229a065c0970069031e02a8064818b02e404b820d000a08643e28ee500e200ec40688bf120d02e604b90152342021c1fe80b8817b10ec03840bb812e10cc1848086801b017c4bf800d00ba02ec4ad805f018a031c05e818b0196021c40680cf039a098a067d141117e027c0b440cb805625da063c09b0a7a02641478d20818b046c05ec05d017a021c05fc02b000502f602e800d00be39e48cc8194801b017402f800c817701544b8897902de394a006c20d12fe000c01580872342003401a40439c7a010c71f40238046316a05cc827003a00ac4c840b789c21c9a025ca0b02de1e4200bc04b002d02ce1c08016816304dc00b40af9822005a056cc43002d02ae83f8016814f34dc00b40a58962005a050c4a5002d027e3358016813b193400b409b8c92005a04cc59b002d025e2578016812b2e7c2728b94812319cc00b408f8952005a046c57d00e1022e6718cde810f021c00b4089830a405466f820c810f19bc734407d805a319a009c013130500ee00b803b0cea04341c0803f1b69004e00980d280ab19bc00b4013802e19bc00b812d095e01fc02e81251376199c3398c37001200c403e92951e464604884825b1b2e4484009805480fb00248bd407ba37e034a03cc63b0c7a2a7a024c049111501160b7804521ee1d3203ac693002d01264f884e513c9003e0248a57006e003a039c43b075e01c2037cdd3002d01b613182610192009c0b1406b805a317a033c8451cf228e201cc0391cb9) (ReplayFast.packedGroup 5 0x9100ea0174000800d001200d4003820d0016017c007800512fe256c4bc802d0006307c015804500c1003e01a8007041a002c39484b50016001c106890719523b9401d400980de0022003c00f00260004005800900be001c0088015002e2034422810900360c3c00e86290ae22d146df81570ff6322c2f38242802f000404e8087002e05640f181eb096a03fc00c80210b2e00bc0274019800202741878022802f000400d830f003a15c42c18038802b017c00a880d05a2021c3558308802b006402f8001002a021c219884500360964187801d0c5215142b88583002e28fa00ec001013a07743a4401b800202740108597091a1d2200ac05f0002027420980148033017c000809d0212336c04380158612006429e8099016a163a008c00f0026002c004805f00020c54008810919b6021c00a8309016a006628b891c802b002402f80130016003c00380110212000418a808d0212336c043807d1c5a05e47384011809a00d2003c01500120004009800f0022017c04e8a05087610cc42281090a8a03a40038bfb037d0056007800b0002005418a8019091a01c200cc001001e027400a831705c602b48558021062a004c043800b0012017c3a489bf140612d40378031218a22fc7918c6d02f50056004800b0aee162401c4011800202741708aa1045a2222007c0130012017c000800f08660734422810906aa015400a8259101a005c3148011014e120401e4011801e017c00080150622004c0e6884506aa04240058a0502ea09fc07481bf02ce0044024891c802f00040558d970a8a32146808024802b002402f800f00aa073442283550026000400a8c83015600642a2872a801f004c000800b0012015401c8119002e4bfc00c886b19060b94401924f057a40d4002800e803312340f48b44802f000402a800b00720274316848125d100560008ca10906174a009c001001b0034005c00b0082306a005c00900de25e402f800b082602e4031804512e1002e043805f002900260048005011e017c009800b202a453493c80ef010e093c00ac0bf12fd002e00580428027002c021801300aa00240479015000a022c02f897b132a005429f80b0802b002402f897f011e00144bc898300062654015801d027e05bc03040138012023c2b28009011e40540028001053644348138cdf12c5002e02f800b0012004c1d68005011e3a6424680630212024a009c087006e004a005c00b007e004e02a8e528017015472e4009800200240068009000202740c0800b001223b40c5875303a5003602a80168013017c25a80090aa200342d28013183602e2009c3af0071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36954 : (runProg 6 (evenMask 217) (s36954,get4 s36954 0) p36954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h84 h85 h90 h96 h98 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s36954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,(R (R Z5228 u22 22) u29 29),Z788,Z788⟩,⟨(R u7 Z1984 7),(R Z6754 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 Z2909 128),(R (R Z7589 u28 28) u98 98),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4310 u26 26) u90 90),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u85 Z1060 85),(R (R Z5370 u26 26) u90 90),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u108 Z2217 108),Z6863,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7802 u98 98),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4722,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,Z5486,Z1372,Z1372⟩,⟨Z2439,(R Z7074 u98 98),Z2439,Z2439⟩,Z3469⟩,⟨⟨(R u108 Z581 108),(R (R (R Z4950 u14 14) u26 26) u90 90),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1720,Z5772,Z1720,Z1720⟩,⟨Z2652,Z7300,Z2652,Z2652⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z5295 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2048,Z6784,Z2048,Z2048⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7688 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z292,(R Z4411 u29 29),Z292,Z292⟩,⟨(R u7 Z1137 7),(R (R Z5386 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2271 108),Z6888,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3317,(R Z7848 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z467,(R (R Z4784 u26 26) u90 90),Z467,Z467⟩,⟨Z1430,(R Z5556 u29 29),Z1430,Z1430⟩,⟨(R u108 Z2487 108),(R (R Z7135 u28 28) u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3546⟩,⟨⟨Z631,(R (R Z5072 u22 22) u84 84),Z631,Z631⟩,⟨Z1788,Z5810,Z1788,Z1788⟩,⟨(R Z2713 u100 100),(R Z7413 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4154 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u90 90),(R (R Z5324 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2089 57),Z6811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R Z7735 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4578,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u32 Z1187 32),(R (R Z5402 u26 26) u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2310,Z6925,Z2310,Z2310⟩,Z3355⟩,⟨⟨Z500,(R Z4846 u100 100),Z500,Z500⟩,⟨(R Z1579 u29 29),(R Z5687 u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2541 121),Z7185,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5132 u84 84) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5849,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7452 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4274 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5353 u26 26) u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6842 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7754 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4639,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R Z5420 u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2402,(R Z6996 u28 28),Z2402,Z2402⟩,Z3415⟩,⟨⟨Z544,(R (R Z4919 u14 14) u84 84),Z544,Z544⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5719,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7252 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3677⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5199 u22 22) u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1924,Z6726,Z1924,Z1924⟩,⟨Z2858,Z7482,Z2858,Z2858⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3979 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u96 96),(R (R Z5233 u22 22) u29 29),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u7 Z1992 7),Z6761,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u128 Z2913 128),(R Z7594 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z247,Z4330,Z247,Z247⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5374 u26 26) u90 90),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u108 Z2222 108),Z6868,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3254,(R (R Z7815 u52 52) u98 98),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4735 u14 14) u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,Z5508,Z1377,Z1377⟩,⟨(R Z2449 u103 103),(R Z7097 u28 28),(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3475⟩,⟨⟨(R u108 Z585 108),(R (R Z4995 u14 14) u100 100),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨Z2658,(R (R Z7354 u28 28) u98 98),Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4058 u14 14) u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z5308 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2055,Z6788,Z2055,Z2055⟩,⟨(R u121 Z2961 121),(R Z7692 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4494 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1149 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2278 108),(R Z6893 u98 98),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3323⟩,⟨⟨Z479,(R (R Z4789 u26 26) u90 90),Z479,Z479⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5571 u29 29),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z7151 u98 98),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3572⟩,⟨⟨Z641,(R (R (R Z5077 u26 26) u84 84) u90 90),Z641,Z641⟩,⟨Z1805,Z5818,Z1805,Z1805⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7421 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4182 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R (R (R Z5329 u26 26) u29 29) u90 90),Z924,Z924⟩,⟨(R u57 Z2102 57),(R Z6816 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),(R Z7740 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4599,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u22 22),(R (R Z5406 u26 26) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6935,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3373⟩,⟨⟨Z518,Z4857,Z518,Z518⟩,⟨Z1595,(R Z5698 u100 100),Z1595,Z1595⟩,⟨(R u121 Z2548 121),Z7195,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R Z5146 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,Z5857,Z1894,Z1894⟩,⟨Z2829,(R Z7461 u98 98),Z2829,Z2829⟩,Z3832⟩⟩,⟨⟨⟨Z159,(R (R Z4286 u26 26) u90 90),Z159,Z159⟩,⟨Z973,(R (R (R Z5357 u26 26) u90 90) u100 100),Z973,Z973⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6847 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3104 128),(R (R Z7761 u28 28) u52 52),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4654,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z5425 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2406,(R Z7009 u98 98),Z2406,Z2406⟩,Z3425⟩,⟨⟨Z548,(R (R (R Z4937 u14 14) u26 26) u90 90),Z548,Z548⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2633,Z7262,Z2633,Z2633⟩,Z3692⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5203 u22 22) u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z6731,Z1937,Z1937⟩,⟨(R Z2872 u103 103),(R Z7520 u52 52),(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4003 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u96 96),(R Z5261 u22 22),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1997 7),Z6772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2923,(R Z7605 u98 98),Z2923,Z2923⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4350,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5378 u26 26) u90 90),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z2226,(R Z6876 u52 52),Z2226,Z2226⟩,⟨(R Z3263 u125 125),(R Z7825 u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4750 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z5531 u29 29) u100 100),Z1384,Z1384⟩,⟨Z2454,Z7119,Z2454,Z2454⟩,Z3501⟩,⟨⟨(R u108 Z591 108),(R Z5009 u14 14),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1736,Z5791,Z1736,Z1736⟩,⟨Z2662,Z7365,Z2662,Z2662⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4094 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z868,(R (R Z5316 u26 26) u90 90),Z868,Z868⟩,⟨Z2076,Z6799,Z2076,Z2076⟩,⟨Z3018,(R Z7707 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),Z4518,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R (R Z5394 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2287 108),Z6898,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3333⟩,⟨⟨Z488,(R (R Z4793 u26 26) u90 90),Z488,Z488⟩,⟨Z1485,(R Z5586 u29 29),Z1485,Z1485⟩,⟨Z2507,(R Z7156 u52 52),Z2507,Z2507⟩,Z3609⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1817 u103 103),Z5827,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z7437,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z3806⟩⟩,⟨⟨⟨Z88,(R (R (R Z4191 u22 22) u26 26) u90 90),Z88,Z88⟩,⟨Z938,(R (R (R Z5333 u26 26) u29 29) u90 90),Z938,Z938⟩,⟨(R u121 Z2119 121),(R Z6831 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3056 121),(R (R Z7745 u28 28) u98 98),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4614,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5410 u26 26) u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2336,(R Z6982 u28 28),Z2336,Z2336⟩,Z3382⟩,⟨⟨Z525,Z4889,Z525,Z525⟩,⟨(R Z1601 u96 96),(R Z5703 u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2560,Z7239,Z2560,Z2560⟩,Z3658⟩,⟨⟨(R u7 Z719 7),(R Z5175 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1903,Z6713,Z1903,Z1903⟩,⟨Z2843,(R Z7467 u98 98),Z2843,Z2843⟩,Z3854⟩⟩,⟨⟨⟨Z163,(R (R Z4295 u26 26) u90 90),Z163,Z163⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5361 u26 26) u90 90) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2202,Z6851,Z2202,Z2202⟩,⟨(R u128 Z3115 128),(R (R Z7768 u28 28) u52 52),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4666,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R Z5451 u100 100),Z1358,Z1358⟩,⟨Z2413,Z7021,Z2413,Z2413⟩,Z3434⟩,⟨⟨Z573,(R (R (R Z4942 u14 14) u26 26) u90 90),Z573,Z573⟩,⟨(R u65 Z1698 65),Z5737,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,(R Z7271 u98 98),Z2643,Z2643⟩,Z3712⟩,⟨⟨Z758,(R (R (R Z5207 u22 22) u26 26) u90 90),Z758,Z758⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6738 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2877 u103 103),(R (R Z7529 u28 28) u52 52),(R Z2877 u103 103),(R Z2877 u103 103)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z5277 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2041,Z6779,Z2041,Z2041⟩,⟨(R u57 Z2940 57),Z7613,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R Z4379 u29 29),Z288,Z288⟩,⟨Z1114,(R (R Z5382 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2234,Z6884,Z2234,Z2234⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7832 u52 52),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z436,(R Z4761 u84 84),Z436,Z436⟩,⟨Z1390,(R Z5540 u29 29),Z1390,Z1390⟩,⟨(R (R Z2479 u44 44) u64 64),Z7125,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3508⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5041 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1771,Z5800,Z1771,Z1771⟩,⟨Z2693,(R Z7390 u52 52),Z2693,Z2693⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4131 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5320 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2080 u103 103),Z6807,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z3022 57),(R Z7716 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4543,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R Z5398 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6906,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3341⟩,⟨⟨(R Z492 u90 90),(R (R Z4797 u26 26) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1553,(R Z5670 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z7166,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3632⟩,⟨⟨Z689,(R (R (R Z5086 u26 26) u84 84) u90 90),Z689,Z689⟩,⟨Z1831,Z5837,Z1831,Z1831⟩,⟨Z2757,(R Z7447 u28 28),Z2757,Z2757⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4254 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R (R (R Z5337 u26 26) u29 29) u90 90),Z958,Z958⟩,⟨(R u121 Z2126 121),(R Z6837 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),(R Z7749 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4623,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5414 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6992 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3388⟩,⟨⟨Z538,(R (R (R Z4904 u14 14) u22 22) u84 84),Z538,Z538⟩,⟨Z1605,(R Z5707 u100 100),Z1605,Z1605⟩,⟨Z2590,(R Z7248 u28 28),Z2590,Z2590⟩,Z3670⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6721 u28 28),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2852,(R Z7472 u52 52),Z2852,Z2852⟩,Z3861⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4302 u26 26) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u85 Z1053 85),(R (R Z5365 u26 26) u90 90),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R Z2210 u44 44),(R Z6858 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3231,(R Z7780 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z387,Z4683,Z387,Z387⟩,⟨(R Z1366 u28 28),Z5462,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2427,Z7042,Z2427,Z2427⟩,Z3445⟩,⟨⟨Z577,(R (R (R Z4946 u14 14) u26 26) u90 90),Z577,Z577⟩,⟨(R u65 Z1704 65),Z5750,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z7277,Z2647,Z2647⟩,Z3722⟩,⟨⟨(R u32 Z777 32),(R (R (R Z5223 u22 22) u29 29) u100 100),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6745,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7564 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3963,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,(R (R Z5230 u22 22) u29 29),Z795,Z795⟩,⟨(R u7 Z1986 7),(R Z6756 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2910,(R Z7590 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4311 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1062 85),(R (R Z5371 u26 26) u90 90),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u108 Z2219 108),Z6864,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u128 Z3242 128),(R (R Z7806 u52 52) u98 98),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4726,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,Z5492,Z1373,Z1373⟩,⟨Z2440,Z7075,Z2440,Z2440⟩,Z3470⟩,⟨⟨(R u108 Z582 108),(R (R (R Z4951 u14 14) u26 26) u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1723,Z5773,Z1723,Z1723⟩,⟨Z2655,Z7302,Z2655,Z2655⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5296 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2052,(R Z6785 u98 98),Z2052,Z2052⟩,⟨(R u121 Z2955 121),(R (R Z7689 u28 28) u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R Z4474 u100 100),Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R Z5387 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2272 108),Z6890,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3318,(R Z7852 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z470,(R (R (R Z4785 u26 26) u29 29) u90 90),Z470,Z470⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5565 u29 29),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u128 Z2488 128),(R Z7145 u98 98),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3547⟩,⟨⟨Z632,(R (R (R Z5073 u26 26) u84 84) u90 90),Z632,Z632⟩,⟨Z1789,Z5811,Z1789,Z1789⟩,⟨(R Z2714 u84 84),(R Z7415 u98 98),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),Z6812,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),(R Z7736 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4587,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1189,(R (R Z5403 u26 26) u90 90),Z1189,Z1189⟩,⟨(R (R Z2316 u46 46) u61 61),Z6926,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3357⟩,⟨⟨Z503,(R Z4848 u100 100),Z503,Z503⟩,⟨Z1590,(R Z5691 u100 100),Z1590,Z1590⟩,⟨(R u121 Z2542 121),Z7189,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5137 u84 84) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1871,Z5850,Z1871,Z1871⟩,⟨Z2825,(R Z7453 u98 98),Z2825,Z2825⟩,Z3829⟩⟩,⟨⟨⟨Z141,(R (R Z4275 u26 26) u90 90),Z141,Z141⟩,⟨(R Z968 u84 84),(R (R (R Z5354 u26 26) u90 90) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6843 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7756 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4647,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5421 u29 29),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2403,(R Z6998 u28 28),Z2403,Z2403⟩,Z3417⟩,⟨⟨Z545,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),Z545,Z545⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5721,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2613,(R Z7254 u28 28),Z2613,Z2613⟩,Z3689⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5200 u22 22) u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,Z6728,Z1925,Z1925⟩,⟨Z2862,(R Z7491 u28 28),Z2862,Z2862⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3986 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z806,(R (R Z5250 u22 22) u100 100),Z806,Z806⟩,⟨(R u7 Z1993 7),(R Z6762 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,(R (R Z7595 u28 28) u52 52),Z2914,Z2914⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4334,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5375 u26 26) u90 90),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u108 Z2223 108),Z6869,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3255,(R (R Z7817 u52 52) u98 98),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z421 65),(R Z4741 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R (R Z5521 u29 29) u100 100),Z1378,Z1378⟩,⟨(R Z2451 u103 103),(R Z7099 u98 98),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3489⟩,⟨⟨(R u108 Z587 108),(R (R Z5000 u14 14) u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1732,Z5778,Z1732,Z1732⟩,⟨Z2659,(R Z7357 u28 28),Z2659,Z2659⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4059 u14 14) u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5311 u22 22),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z2070,(R Z6791 u52 52),Z2070,Z2070⟩,⟨(R u121 Z2962 121),(R Z7694 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4498 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5391 u26 26) u90 90),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u108 Z2280 108),Z6894,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3326⟩,⟨⟨Z481,(R (R Z4790 u26 26) u90 90),Z481,Z481⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5576 u29 29),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u108 Z2498 108),Z7152,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3575⟩,⟨⟨Z644,(R (R (R Z5079 u26 26) u84 84) u90 90),Z644,Z644⟩,⟨(R (R Z1813 u100 100) u103 103),Z5821,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7434 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4186 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R (R (R Z5330 u26 26) u29 29) u90 90),Z926,Z926⟩,⟨(R u121 Z2112 121),Z6817,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),(R (R Z7741 u28 28) u98 98),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4602,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1212,(R (R Z5407 u26 26) u90 90),Z1212,Z1212⟩,⟨(R Z2321 u61 61),Z6939,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3375⟩,⟨⟨Z519,Z4873,Z519,Z519⟩,⟨Z1597,(R Z5699 u100 100),Z1597,Z1597⟩,⟨(R u121 Z2550 121),(R Z7200 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R Z5159 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1895,Z5861,Z1895,Z1895⟩,⟨Z2830,(R Z7463 u98 98),Z2830,Z2830⟩,Z3833⟩⟩,⟨⟨⟨Z160,(R (R Z4290 u26 26) u90 90),Z160,Z160⟩,⟨Z976,(R (R (R Z5358 u26 26) u90 90) u100 100),Z976,Z976⟩,⟨(R u108 Z2166 108),(R Z6848 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3105 108),(R Z7762 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z365 71),Z4659,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1282 u90 90),(R Z5426 u29 29),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2407,(R Z7015 u98 98),Z2407,Z2407⟩,Z3427⟩,⟨⟨Z551,(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),Z551,Z551⟩,⟨(R u1 Z1672 1),Z5734,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),(R Z7265 u98 98),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3696⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5204 u22 22) u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6733,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2874 u103 103),(R Z7524 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4006,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u96 96),(R Z5265 u22 22),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2030,Z6773,Z2030,Z2030⟩,⟨(R u128 Z2924 128),(R Z7607 u98 98),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4355,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u85 Z1103 85),(R (R Z5379 u26 26) u90 90),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2230,Z6877,Z2230,Z2230⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7826,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4751 u22 22) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R Z5537 u29 29),Z1386,Z1386⟩,⟨Z2463,(R Z7120 u98 98),Z2463,Z2463⟩,Z3503⟩,⟨⟨(R u108 Z592 108),(R Z5037 u14 14),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1738,Z5794,Z1738,Z1738⟩,⟨Z2663,Z7367,Z2663,Z2663⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4107 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5317 u26 26) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6800,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3019 57),(R Z7709 u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4523,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5395 u26 26) u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6899 u52 52),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3335⟩,⟨⟨(R Z489 u90 90),(R (R Z4794 u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u85 Z1487 85),(R Z5655 u100 100),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u57 Z2509 57),Z7157,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨Z679,(R (R (R Z5083 u26 26) u84 84) u90 90),Z679,Z679⟩,⟨Z1819,Z5830,Z1819,Z1819⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z7444 u28 28),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4206 u22 22) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R (R (R Z5334 u26 26) u29 29) u90 90),Z940,Z940⟩,⟨(R u121 Z2121 121),Z6832,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3057 121),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4618,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R (R Z5411 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2339,Z6983,Z2339,Z2339⟩,Z3384⟩,⟨⟨Z526,Z4895,Z526,Z526⟩,⟨(R Z1602 u96 96),(R Z5704 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7240 u98 98),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R u7 Z720 7),(R Z5178 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1905,Z6716,Z1905,Z1905⟩,⟨Z2848,Z7468,Z2848,Z2848⟩,Z3858⟩⟩,⟨⟨⟨Z164,(R (R Z4297 u26 26) u90 90),Z164,Z164⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5362 u26 26) u90 90) u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2207,Z6853,Z2207,Z2207⟩,⟨(R u128 (R u108 Z3116 108) 128),(R Z7769 u98 98),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4670,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1361,(R Z5452 u100 100),Z1361,Z1361⟩,⟨Z2423,Z7024,Z2423,Z2423⟩,Z3437⟩,⟨⟨Z574,(R (R (R Z4943 u14 14) u26 26) u90 90),Z574,Z574⟩,⟨(R u65 Z1700 65),Z5740,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,Z7273,Z2644,Z2644⟩,Z3713⟩,⟨⟨Z765,(R (R Z5208 u22 22) u29 29),Z765,Z765⟩,⟨Z1954,(R Z6740 u98 98),Z1954,Z1954⟩,⟨Z2878,(R Z7539 u98 98),Z2878,Z2878⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z5278 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2042,Z6780,Z2042,Z2042⟩,⟨(R u57 Z2941 57),(R Z7616 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R Z4391 u29 29),Z289,Z289⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5383 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2235,Z6885,Z2235,Z2235⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7835 u52 52),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z440,(R Z4767 u84 84),Z440,Z440⟩,⟨Z1391,(R Z5541 u29 29),Z1391,Z1391⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7129 u28 28) u98 98),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3512⟩,⟨⟨(R Z625 u29 29),(R Z5046 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1773,Z5802,Z1773,Z1773⟩,⟨Z2694,(R Z7401 u28 28),Z2694,Z2694⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4142 u84 84) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6808 u28 28),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 Z3029 57),(R Z7725 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4551,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z5399 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6911,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3351⟩,⟨⟨Z493,(R (R Z4798 u26 26) u90 90),Z493,Z493⟩,⟨(R u32 Z1558 32),(R Z5679 u100 100),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 Z2522 57),Z7175,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5838,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u85 Z2758 85),(R Z7448 u28 28),(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4259 u26 26) u29 29) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R (R (R Z5338 u26 26) u29 29) u90 90),Z961,Z961⟩,⟨(R u121 Z2128 121),(R Z6839 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z7751 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4627,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1250 57),(R (R Z5415 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6993 u28 28) u98 98),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3390⟩,⟨⟨Z540,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),Z540,Z540⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5711,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z7249 u28 28) u98 98),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3671⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5196 u22 22) u26 26) u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6723 u98 98),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2853,Z7473,Z2853,Z2853⟩,Z3862⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4303 u26 26) u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u85 Z1054 85),(R (R Z5366 u26 26) u90 90),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z2212 u44 44),(R Z6860 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7798 u98 98),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4702,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,Z5471,Z1368,Z1368⟩,⟨Z2428,(R Z7043 u28 28),Z2428,Z2428⟩,Z3446⟩,⟨⟨Z578,(R (R (R Z4947 u14 14) u26 26) u90 90),Z578,Z578⟩,⟨(R Z1706 u98 98),Z5752,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2648,Z7286,Z2648,Z2648⟩,Z3733⟩,⟨⟨(R u32 Z778 32),(R (R Z5224 u22 22) u29 29),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z6746 u52 52),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7578 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3973 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z797,(R (R Z5231 u22 22) u29 29),Z797,Z797⟩,⟨(R u7 Z1987 7),Z6757,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2911,(R Z7591 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1064 85),(R (R Z5372 u26 26) u90 90),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u108 Z2220 108),Z6866,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u128 Z3245 128),(R Z7809 u98 98),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4727,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1374,Z5493,Z1374,Z1374⟩,⟨Z2443,Z7077,Z2443,Z2443⟩,Z3471⟩,⟨⟨Z583,(R Z4959 u14 14),Z583,Z583⟩,⟨Z1724,Z5775,Z1724,Z1724⟩,⟨Z2656,(R Z7322 u28 28),Z2656,Z2656⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4049 u14 14) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5302 u22 22),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z2053,Z6786,Z2053,Z2053⟩,⟨(R u121 Z2956 121),(R Z7690 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4477 u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1146 7),(R (R Z5388 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2274 108),(R Z6891 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3319⟩,⟨⟨Z473,(R (R (R Z4787 u26 26) u90 90) u100 100),Z473,Z473⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5567 u29 29),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2489,(R Z7147 u98 98),Z2489,Z2489⟩,Z3550⟩,⟨⟨Z635,(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),Z635,Z635⟩,⟨Z1790,Z5816,Z1790,Z1790⟩,⟨(R (R Z2715 u84 84) u100 100),Z7416,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4166 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5326 u26 26) u90 90),Z917,Z917⟩,⟨(R u57 Z2093 57),Z6813,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),(R Z7738 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4594,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u32 Z1191 32),(R (R Z5404 u26 26) u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6929,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3359⟩,⟨⟨Z514,Z4852,Z514,Z514⟩,⟨Z1591,(R Z5695 u100 100),Z1591,Z1591⟩,⟨(R u121 Z2544 121),Z7191,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩,⟨⟨Z705,(R Z5141 u84 84),Z705,Z705⟩,⟨Z1879,Z5852,Z1879,Z1879⟩,⟨Z2826,Z7454,Z2826,Z2826⟩,Z3830⟩⟩,⟨⟨⟨Z155,(R (R Z4278 u26 26) u90 90),Z155,Z155⟩,⟨Z969,(R (R (R Z5355 u26 26) u90 90) u100 100),Z969,Z969⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6845 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u128 Z3102 128),(R (R Z7757 u28 28) u52 52),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4650,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R Z5423 u29 29),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,(R (R Z6999 u28 28) u52 52),Z2404,Z2404⟩,Z3422⟩,⟨⟨Z546,(R (R (R Z4925 u14 14) u22 22) u100 100),Z546,Z546⟩,⟨Z1659,Z5722,Z1659,Z1659⟩,⟨Z2629,(R (R Z7255 u28 28) u52 52),Z2629,Z2629⟩,Z3690⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,(R Z6729 u52 52),Z1928,Z1928⟩,⟨Z2864,(R Z7499 u52 52),Z2864,Z2864⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3990,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u96 96),(R (R Z5251 u22 22) u100 100),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1995 7),(R Z6769 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z2921 128),(R Z7596 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R Z269 u14 14),Z4342,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5376 u26 26) u90 90),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u108 Z2224 108),(R Z6872 u52 52),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3256,(R Z7821 u52 52),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z422 65),(R Z4746 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R (R Z5529 u29 29) u100 100),Z1379,Z1379⟩,⟨(R Z2452 u103 103),Z7100,(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3498⟩,⟨⟨(R u108 Z588 108),(R Z5005 u14 14),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,⟨Z2660,(R Z7359 u28 28),Z2660,Z2660⟩,Z3758⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4082 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R (R Z5313 u26 26) u29 29) u90 90),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z2071,Z6795,Z2071,Z2071⟩,⟨(R u121 Z2963 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4506 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R (R Z5392 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2281 108),Z6895,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3327⟩,⟨⟨Z484,(R (R Z4791 u26 26) u90 90),Z484,Z484⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5579 u29 29),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u128 (R u108 Z2499 108) 128),Z7153,(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3579⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5822,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2719,Z7435,Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4189 u22 22) u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,(R (R (R Z5331 u26 26) u29 29) u90 90),Z928,Z928⟩,⟨(R u121 Z2115 121),(R Z6829 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R (R Z7742 u28 28) u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,Z4607,Z334,Z334⟩,⟨Z1224,(R (R Z5408 u26 26) u90 90),Z1224,Z1224⟩,⟨Z2332,Z6945,Z2332,Z2332⟩,Z3376⟩,⟨⟨Z522,Z4881,Z522,Z522⟩,⟨Z1598,(R Z5701 u100 100),Z1598,Z1598⟩,⟨(R u121 Z2551 121),(R Z7217 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3653⟩,⟨⟨(R u7 Z714 7),(R Z5170 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1897,Z5867,Z1897,Z1897⟩,⟨Z2832,(R Z7465 u98 98),Z2832,Z2832⟩,Z3835⟩⟩,⟨⟨⟨Z161,(R (R Z4291 u26 26) u90 90),Z161,Z161⟩,⟨Z982,(R (R (R Z5359 u26 26) u90 90) u100 100),Z982,Z982⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6849,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u108 Z3107 108),(R (R Z7766 u28 28) u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z366 71),Z4662,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R Z5429 u29 29),Z1341,Z1341⟩,⟨Z2408,Z7017,Z2408,Z2408⟩,Z3428⟩,⟨⟨Z557,(R (R (R (R Z4940 u14 14) u26 26) u90 90) u100 100),Z557,Z557⟩,⟨(R u1 Z1674 1),Z5735,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2640,(R Z7267 u98 98),Z2640,Z2640⟩,Z3708⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5205 u22 22) u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6735,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2875 u103 103),(R Z7526 u28 28),(R Z2875 u103 103),(R Z2875 u103 103)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4010,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z5266 u22 22),Z811,Z811⟩,⟨Z2035,Z6774,Z2035,Z2035⟩,⟨(R Z2927 u118 118),(R Z7609 u98 98),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z284,Z4359,Z284,Z284⟩,⟨(R u85 Z1105 85),(R (R Z5380 u26 26) u90 90),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z2232,(R Z6881 u52 52),Z2232,Z2232⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7830 u52 52),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5538 u29 29),Z1388,Z1388⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7121,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3505⟩,⟨⟨Z593,(R Z5039 u14 14),Z593,Z593⟩,⟨Z1765,Z5796,Z1765,Z1765⟩,⟨Z2664,(R (R Z7375 u52 52) u98 98),Z2664,Z2664⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4114 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R (R Z5318 u26 26) u90 90),Z897,Z897⟩,⟨(R (R Z2078 u100 100) u103 103),Z6801,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z3020 57),(R (R Z7710 u52 52) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4526,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5396 u26 26) u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6900,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3337⟩,⟨⟨(R Z490 u90 90),(R (R Z4795 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u85 Z1490 85),(R Z5657 u100 100),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u57 Z2512 57),Z7158,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨Z680,(R (R (R Z5084 u26 26) u84 84) u90 90),Z680,Z680⟩,⟨Z1822,Z5831,Z1822,Z1822⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R Z7445 u28 28) u98 98),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4218 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R (R (R Z5335 u26 26) u29 29) u90 90),Z942,Z942⟩,⟨(R u121 Z2123 121),Z6833,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),(R (R Z7747 u28 28) u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4619,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5412 u26 26) u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6984 u98 98),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3385⟩,⟨⟨Z529,Z4899,Z529,Z529⟩,⟨(R Z1603 u96 96),(R Z5705 u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7241,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u7 Z722 7),(R Z5189 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1914,Z6718,Z1914,Z1914⟩,⟨Z2850,Z7469,Z2850,Z2850⟩,Z3859⟩⟩,⟨⟨⟨Z165,(R (R Z4298 u26 26) u90 90),Z165,Z165⟩,⟨(R u85 Z1050 85),(R (R Z5363 u26 26) u90 90),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z2208,(R Z6856 u98 98),Z2208,Z2208⟩,⟨(R u108 Z3117 108),(R Z7771 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z370 71),Z4671,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1362 u28 28),(R Z5453 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2425,Z7026,Z2425,Z2425⟩,Z3441⟩,⟨⟨Z575,(R (R (R Z4944 u14 14) u26 26) u90 90),Z575,Z575⟩,⟨(R u65 Z1701 65),Z5741,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z7275,Z2645,Z2645⟩,Z3716⟩,⟨⟨(R u32 Z775 32),(R (R Z5210 u22 22) u100 100),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z6741,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2888,Z7547,Z2888,Z2888⟩,(R Z3899 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z5292 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2044,Z6782,Z2044,Z2044⟩,⟨(R u57 Z2945 57),(R Z7625 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,(R Z4399 u29 29),Z290,Z290⟩,⟨Z1129,(R (R Z5384 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2241,Z6886,Z2241,Z2241⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7846 u52 52),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R Z4768 u22 22) u26 26) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1392,(R Z5549 u29 29),Z1392,Z1392⟩,⟨(R u108 Z2485 108),(R Z7130 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3515⟩,⟨⟨Z628,(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),Z628,Z628⟩,⟨Z1779,Z5803,Z1779,Z1779⟩,⟨Z2697,Z7404,Z2697,Z2697⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4143 u84 84) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R (R Z5322 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2083,Z6809,Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R (R Z7733 u28 28) u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4555,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z5400 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z6916,Z2295,Z2295⟩,Z3352⟩,⟨⟨Z496,(R Z4838 u100 100),Z496,Z496⟩,⟨(R u32 Z1560 32),(R Z5684 u100 100),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2535 121),(R Z7178 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5088 u29 29) u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5842,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u85 Z2761 85),(R Z7450 u28 28),(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R (R (R Z5339 u26 26) u29 29) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2131,(R (R Z6840 u28 28) u98 98),Z2131,Z2131⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7752 u28 28) u52 52),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4635,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1251 57),(R (R Z5416 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2347 u125 125),(R Z6994 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3412⟩,⟨⟨Z541,(R (R Z4910 u14 14) u84 84),Z541,Z541⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5714,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7250 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3672⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5197 u22 22) u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1922 u69 69),Z6724,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2855,Z7480,Z2855,Z2855⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4306 u26 26) u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u85 Z1056 85),(R (R Z5367 u26 26) u90 90),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z2213 u44 44),(R (R Z6861 u52 52) u98 98),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7800 u98 98),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4706,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,Z5472,Z1369,Z1369⟩,⟨Z2430,Z7046,Z2430,Z2430⟩,Z3447⟩,⟨⟨(R u108 Z579 108),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1714,Z5755,Z1714,Z1714⟩,⟨Z2649,Z7294,Z2649,Z2649⟩,Z3735⟩,⟨⟨(R Z780 u14 14),(R (R Z5226 u22 22) u29 29),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z6747,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7586 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R (R Z5232 u22 22) u29 29),Z799,Z799⟩,⟨(R u7 Z1990 7),Z6759,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u128 Z2912 128),(R Z7592 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4327,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 Z1067 85),(R (R Z5373 u26 26) u90 90),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u108 Z2221 108),(R Z6867 u52 52),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u128 Z3247 128),(R (R Z7810 u52 52) u98 98),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4733 u14 14) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5502,Z1375,Z1375⟩,⟨(R Z2448 u103 103),Z7081,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3472⟩,⟨⟨Z584,(R Z4964 u14 14),Z584,Z584⟩,⟨Z1726,Z5776,Z1726,Z1726⟩,⟨Z2657,(R Z7343 u28 28),Z2657,Z2657⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4057 u14 14) u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z5305 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2054,Z6787,Z2054,Z2054⟩,⟨(R u121 Z2957 121),(R Z7691 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4486 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1148 7),(R (R Z5389 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2275 108),Z6892,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3321⟩,⟨⟨Z477,(R (R Z4788 u26 26) u90 90),Z477,Z477⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5568 u29 29),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u128 Z2490 128),(R (R Z7150 u52 52) u98 98),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3560⟩,⟨⟨Z637,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z637,Z637⟩,⟨Z1791,Z5817,Z1791,Z1791⟩,⟨(R (R Z2716 u84 84) u100 100),Z7418,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,(R (R (R (R Z5328 u26 26) u29 29) u90 90) u100 100),Z921,Z921⟩,⟨(R u57 Z2095 57),Z6815,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),(R (R Z7739 u28 28) u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4595,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u32 Z1200 32),(R (R Z5405 u26 26) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6931,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3372⟩,⟨⟨Z515,Z4856,Z515,Z515⟩,⟨Z1592,(R Z5696 u100 100),Z1592,Z1592⟩,⟨(R u121 Z2547 121),(R Z7192 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R Z5145 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,Z5856,Z1893,Z1893⟩,⟨Z2827,Z7456,Z2827,Z2827⟩,Z3831⟩⟩,⟨⟨⟨Z158,(R (R Z4283 u26 26) u90 90),Z158,Z158⟩,⟨Z971,(R (R (R Z5356 u26 26) u90 90) u100 100),Z971,Z971⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6846 u28 28) u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u128 (R u108 Z3103 108) 128),(R Z7760 u28 28),(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4651,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z5424 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2405,Z7003,Z2405,Z2405⟩,Z3424⟩,⟨⟨Z547,(R (R Z4934 u14 14) u22 22),Z547,Z547⟩,⟨(R u1 Z1663 1),Z5729,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z7256 u28 28),Z2632,Z2632⟩,Z3691⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,Z6730,Z1931,Z1931⟩,⟨Z2866,(R Z7512 u28 28),Z2866,Z2866⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4002 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z808 u96 96),(R (R Z5257 u22 22) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1996 7),(R Z6771 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 Z2922 128),(R Z7597 u98 98),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R Z270 u22 22),Z4343,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5377 u26 26) u90 90),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u108 Z2225 108),Z6875,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3257,Z7824,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z424 65),(R Z4749 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R (R Z5530 u29 29) u100 100),Z1381,Z1381⟩,⟨(R Z2453 u103 103),Z7106,(R Z2453 u103 103),(R Z2453 u103 103)⟩,Z3500⟩,⟨⟨(R u108 Z590 108),(R Z5008 u14 14),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1735,Z5790,Z1735,Z1735⟩,⟨Z2661,(R (R Z7360 u28 28) u52 52),Z2661,Z2661⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R Z4086 u14 14),Z35,Z35⟩,⟨Z864,(R (R (R Z5315 u26 26) u90 90) u100 100),Z864,Z864⟩,⟨Z2072,(R Z6796 u28 28),Z2072,Z2072⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7705 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4510 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R Z5393 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2284 108),Z6896,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3328⟩,⟨⟨(R Z487 u90 90),(R (R Z4792 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u85 Z1484 85),(R Z5580 u29 29),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u128 Z2500 128),Z7155,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3606⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5825,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7436 u98 98),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z4190 u22 22) u26 26) u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z935,(R (R (R Z5332 u26 26) u29 29) u90 90),Z935,Z935⟩,⟨(R u121 Z2117 121),Z6830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),(R (R Z7743 u28 28) u98 98),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4610,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5409 u26 26) u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2334,(R Z6961 u28 28),Z2334,Z2334⟩,Z3380⟩,⟨⟨Z523,Z4886,Z523,Z523⟩,⟨(R Z1600 u96 96),(R Z5702 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2556,(R Z7238 u28 28),Z2556,Z2556⟩,Z3656⟩,⟨⟨(R u7 Z716 7),(R Z5172 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,Z5871,Z1902,Z1902⟩,⟨Z2836,(R (R Z7466 u52 52) u98 98),Z2836,Z2836⟩,Z3837⟩⟩,⟨⟨⟨Z162,(R (R Z4294 u26 26) u90 90),Z162,Z162⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5360 u26 26) u90 90) u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2189,Z6850,Z2189,Z2189⟩,⟨(R u128 (R u108 Z3114 108) 128),(R Z7767 u28 28),(R u128 (R u108 Z3114 108) 128),(R u128 (R u108 Z3114 108) 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4663,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1355,(R Z5450 u100 100),Z1355,Z1355⟩,⟨Z2411,(R Z7020 u52 52),Z2411,Z2411⟩,Z3430⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4941 u14 14) u26 26) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1675 1),Z5736,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,(R (R Z7270 u52 52) u98 98),Z2642,Z2642⟩,Z3710⟩,⟨⟨Z754,(R (R (R Z5206 u22 22) u26 26) u90 90),Z754,Z754⟩,⟨(R (R Z1949 u46 46) u54 54),Z6737,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2876 u103 103),(R Z7528 u28 28),(R Z2876 u103 103),(R Z2876 u103 103)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4014,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5274 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2038,(R Z6777 u52 52),Z2038,Z2038⟩,⟨(R u57 Z2939 57),(R (R Z7610 u52 52) u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,Z4366,Z287,Z287⟩,⟨(R u85 Z1108 85),(R (R Z5381 u26 26) u90 90),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2233,(R Z6883 u52 52),Z2233,Z2233⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7831,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4756 u84 84) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5539 u29 29),Z1389,Z1389⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7123,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3506⟩,⟨⟨Z599,(R Z5040 u14 14),Z599,Z599⟩,⟨Z1770,Z5797,Z1770,Z1770⟩,⟨Z2665,Z7378,Z2665,Z2665⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R (R Z5319 u26 26) u90 90),Z909,Z909⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z6804 u52 52),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3021 57),Z7713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4539,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5397 u26 26) u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6901,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3339⟩,⟨⟨(R Z491 u90 90),(R (R Z4796 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5661 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z7164,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨Z683,(R (R (R Z5085 u26 26) u84 84) u90 90),Z683,Z683⟩,⟨Z1825,Z5832,Z1825,Z1825⟩,⟨(R (R Z2745 u21 21) u61 61),(R Z7446 u28 28),(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4239 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R (R (R Z5336 u26 26) u29 29) u90 90),Z943,Z943⟩,⟨(R u121 Z2125 121),Z6834,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),(R Z7748 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4622,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5413 u26 26) u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6985,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3386⟩,⟨⟨Z535,Z4902,Z535,Z535⟩,⟨(R Z1604 u96 96),(R Z5706 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7243,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5193 u22 22) u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6720,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2851,Z7471,Z2851,Z2851⟩,Z3860⟩⟩,⟨⟨⟨Z166,(R (R Z4299 u26 26) u90 90),Z166,Z166⟩,⟨(R u85 Z1051 85),(R (R Z5364 u26 26) u90 90),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z2209,(R Z6857 u98 98),Z2209,Z2209⟩,⟨Z3211,Z7777,Z3211,Z3211⟩⟩,⟨⟨Z386,Z4679,Z386,Z386⟩,⟨(R Z1364 u28 28),Z5461,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2426,Z7030,Z2426,Z2426⟩,Z3443⟩,⟨⟨(R u108 Z576 108),(R (R (R Z4945 u14 14) u26 26) u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1703 65),Z5742,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z7276 u52 52),Z2646,Z2646⟩,Z3719⟩,⟨⟨Z776,(R Z5215 u22 22),Z776,Z776⟩,⟨(R (R Z1973 u98 98) u118 118),Z6743,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7559 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z5293 u22 22),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z2047,(R Z6783 u28 28),Z2047,Z2047⟩,⟨(R u57 Z2947 57),(R Z7630 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,(R Z4407 u29 29),Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5385 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2269 108),Z6887,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7847,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4781 u22 22),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1393,(R Z5550 u29 29),Z1393,Z1393⟩,⟨(R u128 (R u108 Z2486 108) 128),(R Z7132 u28 28),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3545⟩,⟨⟨Z629,(R (R Z5066 u22 22) u84 84),Z629,Z629⟩,⟨Z1787,Z5806,Z1787,Z1787⟩,⟨Z2703,(R Z7409 u52 52),Z2703,Z2703⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4150 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5323 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R Z6810 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R Z7734 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5401 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2306,Z6923,Z2306,Z2306⟩,Z3353⟩,⟨⟨Z499,(R Z4842 u100 100),Z499,Z499⟩,⟨(R u32 Z1562 32),(R Z5685 u100 100),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 Z2538 121),Z7179,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3641⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5114 u29 29) u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5846,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u85 Z2764 85),(R (R Z7451 u28 28) u52 52),(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4269 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R (R (R Z5352 u26 26) u90 90) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2136,(R Z6841 u28 28),Z2136,Z2136⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7753 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4638,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5417 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2401,(R Z6995 u28 28),Z2401,Z2401⟩,Z3413⟩,⟨⟨Z543,(R (R Z4914 u14 14) u84 84),Z543,Z543⟩,⟨(R u32 Z1614 32),Z5715,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7251 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3675⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5198 u22 22) u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6725,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2856,(R Z7481 u52 52),Z2856,Z2856⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4307 u26 26) u90 90),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u85 Z1058 85),(R (R Z5369 u26 26) u90 90),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u108 Z2216 108),(R Z6862 u98 98),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7801 u52 52) u98 98),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4711,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5480,Z1370,Z1370⟩,⟨Z2431,(R Z7072 u28 28),Z2431,Z2431⟩,Z3449⟩,⟨⟨Z580,(R (R (R Z4949 u14 14) u26 26) u90 90),Z580,Z580⟩,⟨Z1715,Z5766,Z1715,Z1715⟩,⟨Z2651,(R Z7299 u98 98),Z2651,Z2651⟩,Z3737⟩,⟨⟨Z785,(R (R Z5227 u22 22) u29 29),Z785,Z785⟩,⟨(R u7 Z1981 7),Z6751,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7588 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36954 ok36954)
