import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s39669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (node (lf 97318390292621) (lf 918820093407363100) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 7822338331533634011208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 129757540335786) (lf 7674701299961603538964) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 95118293049477) (lf 12214255627) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669463) (lf 123158724870216) (lf 135802102669463) (lf 135802102669463)) (node (lf 2023623) (lf 9150621008329054142554) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 936849887898239002) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261025489527668744) (lf 125351842578443) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1441187619047604256) (lf 8265042159511796252716) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338127) (lf 936849886690279432) (lf 6510338127) (lf 6510338127)) (node (lf 3195157) (lf 1044936279760633894) (lf 3195157) (lf 3195157))) (node (node (lf 15101075617) (lf 105563585773596) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 1008906379606097974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 8560027917512914272268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 7674755369545411149892) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 9150593952646429409308) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 981894677446475848) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211047) (lf 7010501420816051503126) (lf 7584211047) (lf 7584211047))) (node (node (lf 1319049) (lf 917515) (lf 1319049) (lf 1319049)) (node (lf 136902151184567) (lf 14227996756) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040009) (lf 909831586185822270) (lf 2040009) (lf 2040009)) (node (lf 893021) (lf 8191120068630932701216) (lf 893021) (lf 893021))) (node (node (lf 18143888236565) (lf 15033171992) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 8412697176895033917484) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 8560199052099731406856) (lf 17248821471) (lf 17248821471)) (node (lf 3326235) (lf 7453340383171314171946) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 8043555121041219354652) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 8486403096093294919738) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 936849886958714892) (lf 127008828350631) (lf 127008828350631)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 105565330604086) (lf 1466531) (lf 1466531)) (node (lf 5704933443) (lf 954875278705459276) (lf 5704933443) (lf 5704933443)) (node (lf 13577312605488510992464) (lf 8191210135125922136086) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 918834384642424839) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454618) (lf 16643981424) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066955) (lf 7674512142180183867400) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248821441) (lf 7305793446681575456800) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506840682645) (lf 100063074762776) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734412128323) (lf 8486340043499488362550) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 8560181059691454447664) (lf 3260711) (lf 3260711))) (node (node (lf 10847144907794593103878) (lf 7084387479601361141788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 981886980865081402) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243913) (lf 7453160227091591118868) (lf 62129454243913) (lf 62129454243913)) (lf 3260753))) (node (node (node (lf 13422895236) (lf 105557411430411) (lf 13422895236) (lf 13422895236)) (node (lf 34638307680295) (lf 125356808634426) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726246480931749908) (lf 8412697198885266473044) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859795) (lf 7305631313796454940698) (lf 1859795) (lf 1859795))) (node (node (lf 14295474325) (lf 1008911876090232843) (lf 14295474325) (lf 14295474325)) (node (lf 4228341815) (lf 8264979109117012951084) (lf 4228341815) (lf 4228341815)) (node (lf 6510321693) (lf 7674566185375712411656) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 1044936279626416164) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 1026932871938015256) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342661) (lf 8486403093894271664182) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076773038304034852) (lf 7305604284502109274124) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309873) (lf 999913478834339920) (lf 3309873) (lf 3309873))) (node (node (lf 12550774955) (lf 8486367050803601473564) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 8486421113790339317824) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425608) (lf 6272631656766815633428) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244383)))) (node (node (node (node (lf 548869) (lf 3309929) (lf 548869) (lf 548869)) (node (lf 130304007577765) (lf 8412670146501176623132) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 8486421118188385828936) (lf 5436465227) (lf 5436465227)) (node (lf 7584194637) (lf 8560172037099036901396) (lf 7584194637) (lf 7584194637))) (node (node (lf 918828892453707908) (lf 13422362635) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005335) (lf 1035953266137808996) (lf 14967005335) (lf 14967005335)) (node (lf 2039929) (lf 8191210137324945391642) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 981870486713761816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744825) (lf 9150485875051465343020) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321435) (lf 7231979435594699227144) (lf 15101321435) (lf 15101321435)) (node (lf 3227927) (lf 7674701309857208188966) (lf 3227927) (lf 3227927))) (node (node (lf 2885984291) (lf 119857237147676) (lf 2885984291) (lf 2885984291)) (node (lf 13490512067) (lf 7822284280641524072506) (lf 13490512067) (lf 13490512067)) (node (lf 108203214755541699262988326) (lf 828755799320117260) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408193) (lf 8560289157077627813956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 102266124582956) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 1008916275210747976) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927727) (lf 7010555464011580047382) (lf 7449927727) (lf 7449927727))) (node (node (lf 1712289) (lf 837764092583575563) (lf 1712289) (lf 1712289)) (node (lf 34638710399003) (lf 126458467762266) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711950537) (lf 5682227753418909384712) (lf 16711950537) (lf 16711950537)) (node (lf 2105581) (lf 882806692772347936) (lf 2105581) (lf 2105581))) (node (node (lf 18143888187405) (lf 16643981336) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 9150593961442522431532) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 8781695088973470040072) (lf 15101304993) (lf 15101304993)) (node (lf 3490077) (lf 936849889374634032) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565667) (lf 774704905331245084) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532530700077023300) (lf 8043699252721969889338) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 135805189808295) (lf 7453340366678639755276) (lf 135805189808295) (lf 135805189808295)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 8486484170782192386124) (lf 14295916739) (lf 14295916739)) (node (lf 974965) (lf 7674728322658879438870) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 100063074762759) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124077) (lf 7527091331768779194412) (lf 4094124077) (lf 4094124077)) (node (lf 999920078253867210) (lf 7231799291609604079624) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 8560181050895361425440) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084556) (lf 954865381221548056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 7527136373262611120182) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 936853188446388286) (lf 3195179) (lf 3195179))) (node (node (lf 127005875298467) (lf 8043618171436002656284) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1026922977138868282) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 6125012668180596998164) (lf 66527500738633) (lf 66527500738633)) (lf 3391829))) (node (node (node (lf 614411) (lf 10469212171) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 109964048269376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916693) (lf 8412724220483030745172) (lf 14295916693) (lf 14295916693)) (node (lf 991349) (lf 828755800259641370) (lf 991349) (lf 991349))) (node (node (lf 30238650343447) (lf 981896874993221643) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691405495) (lf 7379562415175108132908) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305051) (lf 7231871349203642138632) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 8560145024297365651492) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749209) (lf 119854284357656) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377247941) (lf 8043699250522946633782) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 8559982881516640485388) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 7674728344649111994430) (lf 3424567) (lf 3424567))) (node (node (lf 26941055131685) (lf 7822320292945868685340) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 8265096213702441074752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960203) (lf 7010510426915794632724) (lf 16040960203) (lf 16040960203)) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 1062944631225090188) (lf 8265123215508996046876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 8265096218100487585864) (lf 5302214727) (lf 5302214727)) (node (lf 7315497005) (lf 8560226080294565445652) (lf 7315497005) (lf 7315497005))) (node (node (lf 385055) (lf 14227767307) (lf 385055) (lf 385055)) (node (lf 7010591510958326464662) (lf 125358016593996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716375) (lf 666609718516678668) (lf 16577716375) (lf 16577716375)) (node (lf 17249018103) (lf 8560181047596826542106) (lf 17249018103) (lf 17249018103))) (node (node (lf 120409073885339) (lf 11543085080) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197695665) (lf 8412634126500250615852) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 7305793433487435923464) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424537) (lf 8560226090190170095654) (lf 3424537) (lf 3424537))) (node (node (lf 12013838499) (lf 10469900316) (lf 12013838499) (lf 12013838499)) (node (lf 126457260597442) (lf 8486367067296275890234) (lf 126457260597442) (lf 126457260597442)) (node (lf 128108608643239) (lf 8560054939110678544396) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522881) (lf 8560226107782356140102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 1369129474381430828) (lf 116559775957036) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12396716473473078771784) (lf 9150611991234194735176) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946225) (lf 891813891356016662) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455803985946) (lf 126458870415456) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232909905947) (lf 7674476113383164837896) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986733119) (lf 999900283084193824) (lf 7986733119) (lf 7986733119))) (node (node (lf 85837127663781805736230924) (lf 1008900880973791256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13624729795) (lf 1116987273641852972) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 6051198665889813790732) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244321) (lf 7453340386469849055280) (lf 3244321) (lf 3244321))) (node (node (lf 125905692565637) (lf 7379517370382741323804) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 8043735281518988918842) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076843046387410583718) (lf 8560181039900245147660) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260747))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 12416606357) (lf 12214730806) (lf 12416606357) (lf 12416606357)) (node (lf 1728659) (lf 1008918474234003532) (lf 1728659) (lf 1728659)) (node (lf 974899) (lf 7674755344256643710998) (lf 974899) (lf 974899))) (node (node (lf 10182728842672787832836) (lf 918836583665713163) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009373) (lf 8486322023603420708908) (lf 4094009373) (lf 4094009373)) (node (lf 999919527894007962) (lf 5903651732698609958920) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 7010510435711887654948) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 981890277923356696) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 8412580088802280210486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162520133) (lf 7674521151578461880332) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391789) (lf 909834889216999492) (lf 3391789) (lf 3391789))) (node (node (lf 15436529831) (lf 837755300114546716) (lf 15436529831) (lf 15436529831)) (node (lf 13758980291) (lf 8265042170506912530496) (lf 13758980291) (lf 13758980291)) (node (lf 13282196222757368004680) (lf 6125039689778361270292) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539285))) (node (node (node (lf 9887797112474035109892) (lf 864776894657298443) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105015777091763) (lf 123158187999296) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510330671253) (lf 1026937270790029396) (lf 121510330671253) (lf 121510330671253)) (node (lf 991351) (lf 8560054946807259938842) (lf 991351) (lf 991351))) (node (node (lf 10256632915856606773254) (lf 112157702848519) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12886466742) (lf 8265006130714777223212) (lf 12886466742) (lf 12886466742)) (node (lf 15101305045) (lf 7010555456314998652936) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 828759099599880230) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293657) (lf 1035953265466703896) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172896167502018) (lf 8043735279319965663286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062977070778040516) (lf 6272613637970259607564) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391803) (lf 8781541996272953114686) (lf 3391803) (lf 3391803))) (node (node (lf 26941055082509) (lf 8486403079600620503068) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 8412697187890150195264) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906463915) (lf 7453277320681902964756) (lf 15906463915) (lf 15906463915)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 9150566931048665137180) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 9150539933640156676168) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 828750302432985110) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155209) (lf 15033171979) (lf 1155209) (lf 1155209)) (node (lf 9076653869361651826838) (lf 119860995244116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745097) (lf 855780694075883568) (lf 1745097) (lf 1745097)) (node (lf 141303956185273) (lf 8781650062872800903194) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119859250954395) (lf 13422362648) (lf 119859250954395) (lf 119859250954395)) (node (lf 1153027620231119024) (lf 8043735273822407524396) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401323032608) (lf 8560172030501967134728) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195163) (lf 891813892698193962) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 7084324429206577840156) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 7822320309438543102010) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 8560081960708442816524) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227973) (lf 8560289163674697580624) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 12886352044) (lf 126455380754476) (lf 12886352044) (lf 12886352044)) (node (lf 15101206729) (lf 8043735291414593568844) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 1071957876451164182) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 94565516541959) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 15301738596) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287955624935450) (lf 828743704423596040) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640521278) (lf 7453340377673756033056) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86322065875085) (lf 1116987273641295896) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 7822257256844736544822) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 828743704692031500) (lf 6778806307) (lf 6778806307)) (node (lf 3227941) (lf 7305793455477668479024) (lf 3227941) (lf 3227941))) (node (node (lf 30239724199971) (lf 8264961085922410414108) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512009) (lf 954865383100809274) (lf 13490512009) (lf 13490512009)) (node (lf 62129454243941) (lf 828744804740546580) (lf 62129454243941) (lf 62129454243941)) (lf 3490125))) (node (node (node (lf 1188963496369373188) (lf 196619) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12349489300) (lf 112162668904506) (lf 12349489300) (lf 12349489300)) (node (lf 46734814781461) (lf 9150611993433217990732) (lf 46734814781461) (lf 46734814781461)) (node (lf 13651122103079349665842) (lf 6051252716781923729434) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108525670547) (lf 102262098051083) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592315) (lf 7379535393577343860780) (lf 4362592315) (lf 4362592315)) (node (lf 6241869901) (lf 828750301493461000) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 828759099465662500) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 981894675969933336) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 7822320307239519846454) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 6272586616372495335436) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178801) (lf 1071964475802632260) (lf 3178801) (lf 3178801))) (node (node (lf 10994466657705893576714) (lf 7822284264148849655836) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 9150485886046581620800) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 7305631310497920057364) (lf 136904835915977) (lf 136904835915977)) (lf 3473755))) (node (node (node (lf 13758472325) (lf 1008892084880637963) (lf 13758472325) (lf 13758472325)) (node (lf 105015777091735) (lf 136352327729216) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 1008926170815397978) (lf 1728663) (lf 1728663)) (node (lf 974903) (lf 8191147086930162090010) (lf 974903) (lf 974903))) (node (node (lf 13745439023113) (lf 1008926169741606923) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 9150449846254446313516) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 8560081958509419560968) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 891813892429758502) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207516225560) (lf 136347495825432) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670172895966150788) (lf 8265123229802647207990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070777794724) (lf 7453205258689818394636) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3522875) (lf 8560289153779092930622) (lf 3522875) (lf 3522875))) (node (node (lf 90673421238059478307651596) (lf 8043699236229295472668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 1008911877164236864) (lf 114912724033677) (lf 114912724033677)) (node (lf 15235375275) (lf 1044936278552674324) (lf 15235375275) (lf 15235375275)) (lf 3457381))))) (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 8043699260418551283784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857051963562) (lf 8560145015501272629268) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 112710479093893) (lf 12482723851) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642841255) (lf 125357748158536) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 1026943867859796064) (lf 1630359) (lf 1630359)) (node (lf 2023655) (lf 1044936278955327514) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 10469212184) (lf 1269787) (lf 1269787)) (node (lf 1441187618913386528) (lf 8412616112101741101100) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338079) (lf 999900281473581064) (lf 6510338079) (lf 6510338079)) (node (lf 3227925) (lf 1071957877524906022) (lf 3227925) (lf 3227925))) (node (node (lf 123158188531868) (lf 109961632350236) (lf 123158188531868) (lf 123158188531868)) (node (lf 12027736542807803314182) (lf 1116992771199991862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029808136231) (lf 828753600296828940) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 8560199085085080240196) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 8486529180390187106332) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 9150566955237920948296) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211023) (lf 8560027923010472411158) (lf 7584211023) (lf 7584211023))) (node (node (lf 1450121) (lf 16643981319) (lf 1450121) (lf 1450121)) (node (lf 16711688377) (lf 136353669906516) (lf 16711688377) (lf 16711688377)) (node (lf 15101239497) (lf 936853183950094398) (lf 15101239497) (lf 15101239497)) (node (lf 892989) (lf 828759099197227040) (lf 892989) (lf 892989))) (node (node (lf 18143888236557) (lf 15301640216) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 8486484153190006341676) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 8191291192222633558024) (lf 15101321377) (lf 15101321377)) (node (lf 3375389) (lf 8191210146121038413866) (lf 3375389) (lf 3375389))) (node (node (lf 1315075282931302404) (lf 8264916049926136627228) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120437257) (lf 900822187572265018) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 1044936278015803404) (lf 135805726941383) (lf 135805726941383)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 1466515) (lf 109963377180726) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 9150539935839179931724) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510992432) (lf 8560145016600784257046) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 918834384642424843) (lf 14161207443) (lf 14161207443)) (node (lf 104466155389082) (lf 6863008545114027376684) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066907) (lf 8559955857719852957704) (lf 122610245066907) (lf 122610245066907)) (node (lf 141303889002688) (lf 7674728328156437577760) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 121506840682637) (lf 864793387331960856) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 837769593765707830) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 7674512144379207122956) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 8560226095687728234544) (lf 3309863) (lf 3309863))) (node (node (lf 10847144912192639614982) (lf 7379535384781250838556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638077641) (lf 9150566947541339553850) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 7674521155976508391444) (lf 66527500755017) (lf 66527500755017)) (lf 3293521))) (node (node (node (lf 106507) (lf 123151744958475) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262509764628) (lf 8486484175180238897236) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1859763) (lf 8560009910810986151962) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 105560632983563) (lf 14295408773) (lf 14295408773)) (node (lf 4228309039) (lf 8412553061706957799468) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 8560009900915381501960) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 7231979450987862016036) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 112157702848536) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 900819988549009462) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425509) (lf 7453178237092054122508) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326257) (lf 1044949475108126800) (lf 3326257) (lf 3326257))) (node (node (lf 12550758563) (lf 864776897878818844) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 918839884616663104) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080093896) (lf 6493992585651732906004) (lf 136355080093896) (lf 136355080093896)) (lf 3277151)))) (node (node (node (node (lf 548871) (lf 3342697) (lf 548871) (lf 548871)) (node (lf 130303739076749) (lf 8486457122796149047324) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 918844282663174216) (lf 5436465223) (lf 5436465223)) (node (lf 7584194605) (lf 8560181044298291658772) (lf 7584194605) (lf 7584194605))) (node (node (lf 253963) (lf 13690830855) (lf 253963) (lf 253963)) (node (lf 135802505322663) (lf 116561923440716) (lf 135802505322663) (lf 135802505322663)) (node (lf 14161600663) (lf 9150621013826612281444) (lf 14161600663) (lf 14161600663)) (node (lf 1693419988264583272) (lf 8560145018799807512602) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85232590957989897410068490) (lf 1026906483658555416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 7822338316140471222316) (lf 106115691323553) (lf 106115691323553)) (node (lf 15034212570) (lf 7305766411889671651336) (lf 15034212570) (lf 15034212570)) (node (lf 3277079) (lf 8560145025396877279270) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 123155772080156) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 8043645209526441345082) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118569510) (lf 7010528436916257636364) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440961) (lf 7674755370644922777670) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 105564659515436) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 9150593976835685220424) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13503521126143398363182) (lf 8560081966206000955414) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1712305) (lf 864785690750451723) (lf 1712305) (lf 1712305)) (node (lf 34638576050203) (lf 14630649946) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354475966664) (lf 5903588682303826657288) (lf 136354475966664) (lf 136354475966664)) (node (lf 2105565) (lf 891813892027105312) (lf 2105565) (lf 2105565))) (node (node (lf 85837127663781805736280084) (lf 864785690750451736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713411) (lf 1026915280557473836) (lf 13624713411) (lf 13624713411)) (node (lf 17248821457) (lf 5534689831825006821388) (lf 17248821457) (lf 17248821457)) (node (lf 3522845) (lf 1044936280431722544) (lf 3522845) (lf 3522845))) (node (node (lf 15369281699) (lf 9150359765465805717532) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614661) (lf 8265060181606887161914) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266394310) (lf 7674701295563557027852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 12550824099) (lf 123157516910646) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 981896876469731404) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 8560172038198548529174) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 100063074762763) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 7822239236948668891180) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253867162) (lf 7305586267904576503816) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260675) (lf 8560199065293870940192) (lf 3260675) (lf 3260675))) (node (node (lf 990878240020267148) (lf 981886979388424216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412128261) (lf 7822284278442500816950) (lf 46734412128261) (lf 46734412128261)) (node (lf 1859779) (lf 7010438364923710062604) (lf 1859779) (lf 1859779)) (node (lf 3244331) (lf 1044939579503476798) (lf 3244331) (lf 3244331))) (node (node (lf 12215181474) (lf 8264979100320919928860) (lf 12215181474) (lf 12215181474)) (node (lf 99739700883462732043010058) (lf 7527172407557188288576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 7010456383720266088468) (lf 66528037642313) (lf 66528037642313)) (lf 3424597))) (node (node (node (lf 1155085) (lf 774704900767711243) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 112163071557696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112149942421) (lf 8486511196778003169364) (lf 117112149942421) (lf 117112149942421)) (node (lf 958565) (lf 7010528444612839030810) (lf 958565) (lf 958565))) (node (node (lf 84022336846697872777953286) (lf 1008918473160097799) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935583414) (lf 7527136367765052981292) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832853205) (lf 7674593206973476683784) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 8560172045895129923620) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 1026943867054456856) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 8265060179407863906358) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132901) (lf 8781343810401557757964) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506487) (lf 8560172060188781084734) (lf 3506487) (lf 3506487))) (node (node (lf 26941055131661) (lf 8043681221830785957916) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 8412670166292385923136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960171) (lf 8781397857995132813332) (lf 16040960171) (lf 16040960171)) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 1062946280693858444) (lf 8412697168098940895260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 8412670170690432434248) (lf 6375989323) (lf 6375989323)) (node (lf 1941733) (lf 8560289130689348747284) (lf 1941733) (lf 1941733))) (node (node (lf 647199) (lf 14630469639) (lf 647199) (lf 647199)) (node (lf 9076653869361651925158) (lf 126457528238156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577519767) (lf 101165808132128) (lf 16577519767) (lf 16577519767)) (node (lf 16712130793) (lf 8191291202118238208026) (lf 16712130793) (lf 16712130793))) (node (node (lf 120409073868947) (lf 12214255640) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695649) (lf 8486421102795223040044) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348688) (lf 7453367386077380771848) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490073) (lf 828759099868315690) (lf 3490073) (lf 3490073))) (node (node (lf 15235063971) (lf 136349911810076) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 864793390553235514) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 828759097855049740) (lf 135805726957799) (lf 135805726957799)) (node (lf 3547567) (lf 8560289158177139441734) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 1369155862660497452) (lf 119858310889516) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 123709085556937) (lf 1035937872975020104) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 936849887629803542) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 11584825526706189451290) (lf 15033303136) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909840411) (lf 8559919828922833928200) (lf 52232909840411) (lf 52232909840411)) (node (lf 7449862207) (lf 1044936279357980704) (lf 7449862207) (lf 7449862207))) (node (node (lf 88521223397525) (lf 1026915279751708696) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 7084387493895012302902) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 6124985642184786214924) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 7674701315354766327856) (lf 3277089) (lf 3277089))) (node (node (lf 15369281669) (lf 7527091322972686172188) (lf 15369281669) (lf 15369281669)) (node (lf 14027399367) (lf 8265096210403906191418) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266164902) (lf 8191264172823892541452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375437))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 12013838485) (lf 136351656640566) (lf 12013838485) (lf 12013838485)) (node (lf 14698569923) (lf 9150593979034708475980) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 8560199059796312801302) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 954865381221548043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11658630518499585654812) (lf 819749697698054188) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1810525) (lf 7231817306008113594376) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 828755800930730020) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 1026926274868150296) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 864791191529979958) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930430971973) (lf 8559964867118130970636) (lf 59930430971973) (lf 59930430971973)) (node (lf 3457325) (lf 936856486981271620) (lf 3457325) (lf 3457325))) (node (node (lf 126456052375714) (lf 9150422815860589019164) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698520779) (lf 8412616123096857378880) (lf 14698520779) (lf 14698520779)) (node (lf 13282196226605860044872) (lf 828750302298767380) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3359067))) (node (node (node (lf 9887797121270128132100) (lf 918820090991050763) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107957927) (lf 125357211287616) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 9150611997831264501844) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 828759098794573850) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 112157702848523) (lf 12282159251) (lf 12282159251)) (node (lf 12819316918) (lf 8412580083304722071596) (lf 12819316918) (lf 12819316918)) (node (lf 15101305037) (lf 7231916385199915925512) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 7010555472807673069606) (lf 3162383) (lf 3162383))) (node (node (lf 10625612834976808796184) (lf 125351842578456) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7822338331541218279556) (lf 8265096208204882935862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062977070778040484) (lf 828750301761896460) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3440955) (lf 8560199081786545356862) (lf 3440955) (lf 3440955))) (node (node (lf 33538393350157) (lf 900805694897848348) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 8486484164185122619456) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040878283) (lf 8560081965106489327636) (lf 16040878283) (lf 16040878283)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8265123239698251857992) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 7010483406417541988374) (lf 15906676909) (lf 15906676909))) (node (node (lf 1319053) (lf 15301640203) (lf 1319053) (lf 1319053)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040021) (lf 1044931878425788464) (lf 2040021) (lf 2040021)) (node (lf 17249018041) (lf 8560027928508030550048) (lf 17249018041) (lf 17249018041))) (node (node (lf 981886983818403986) (lf 13690830872) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1153027620231119008) (lf 8265096202707324796972) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321437) (lf 7674737322161552801800) (lf 15101321437) (lf 15101321437)) (node (lf 3244315) (lf 936849888971980842) (lf 3244315) (lf 3244315))) (node (node (lf 12013887651) (lf 7379472334386467536924) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 8043681238323460374586) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 855785093665898508) (lf 128108608413863) (lf 128108608413863)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 3959873587) (lf 11543642156) (lf 3959873587) (lf 3959873587)) (node (lf 123159329734856) (lf 8265096220299510841420) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695729) (lf 7231979443291280621590) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 94565516541963) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765561280206010400794) (lf 7231790284410349322248) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210014103650366) (lf 7674701306558673305632) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506572230805) (lf 837769590141796376) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 8043618185729653817398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 7010429357724455305228) (lf 6913024067) (lf 6913024067)) (node (lf 3162407) (lf 7674728336952530599984) (lf 3162407) (lf 3162407))) (node (node (lf 56628540137507) (lf 8412535038512355262492) (lf 56628540137507) (lf 56628540137507)) (node (lf 128106595147913) (lf 9150539925943575281722) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755045) (lf 7010438369321756573716) (lf 66527500755045) (lf 66527500755045)) (lf 3178833))) (node (node (node (lf 9740205143286557491204) (lf 94560952975371) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11946721428) (lf 116560715481146) (lf 11946721428) (lf 11946721428)) (node (lf 12544308438262509879364) (lf 1035940071998275660) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023651) (lf 6125039693076896153626) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 918839882200645643) (lf 14295408787) (lf 14295408787)) (node (lf 4362592311) (lf 7527109346167288709164) (lf 4362592311) (lf 4362592311)) (node (lf 6241869853) (lf 7010483398720960593928) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 1026930672914726936) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 8043681236124437119030) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 6493947545257412608012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 936857586492899398) (lf 3211569) (lf 3211569))) (node (node (lf 10994520702000933650442) (lf 8043645193033766928412) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 7822338327135587500096) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 7453205263087864905748) (lf 136904835899593) (lf 136904835899593)) (lf 3490139))) (node (node (node (lf 11611119757) (lf 85769423388683) (lf 11611119757) (lf 11611119757)) (node (lf 135802505339063) (lf 112163608428616) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827015) (lf 9150593986731289870426) (lf 1827015) (lf 1827015)) (node (lf 7986798647) (lf 8560081968405024210970) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768329) (lf 1026940568519524363) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047702576) (lf 7527172396562072010796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 855785093397463048) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 909828290939273254) (lf 3293455) (lf 3293455))) (node (node (lf 12953329821) (lf 94568469331996) (lf 12953329821) (lf 12953329821)) (node (lf 8412670172896167501956) (lf 8412697182392592056374) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 8560009903114404757516) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 8781695118660283990078) (lf 3277117) (lf 3277117))) (node (node (lf 90673421238057828838834188) (lf 8265060165114212745244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 9150593972437638709312) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723248842) (lf 7231979442191768993812) (lf 130857723248842) (lf 130857723248842)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 8043735265026314502172) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 7453367392674450538516) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 12885426187) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642841239) (lf 126457259802696) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 9150621011627589025888) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 7453340374375221149722) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 774704900767711256) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 8486403088396713525292) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087631) (lf 1044936277747367944) (lf 6376087631) (lf 6376087631)) (node (lf 3277077) (lf 7231979452087373643814) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 112160655638556) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347334) (lf 7379562422871689527354) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118798918) (lf 7010510422517748121612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3350935) (lf 8191291225207982391364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 1026906484464451612) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 8412724213885960978504) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210991) (lf 828753600967917590) (lf 7584210991) (lf 7584210991))) (node (node (lf 1712265) (lf 16643981323) (lf 1712265) (lf 1712265)) (node (lf 136352328261814) (lf 123159932829786) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950549) (lf 1044949470611832912) (lf 16711950549) (lf 16711950549)) (node (lf 761917) (lf 8560081971703559094304) (lf 761917) (lf 761917))) (node (node (lf 51129505521691) (lf 15435874328) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033730115) (lf 981879284283686956) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 8560226073697495678984) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391773) (lf 8560172049193664806954) (lf 3391773) (lf 3391773))) (node (node (lf 10773348923200854310916) (lf 8412490002516081475612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 9150485882748046737466) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941351) (lf 7231979437793722482700) (lf 135805726941351) (lf 135805726941351)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 12550856883) (lf 112162400469046) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 8265123241897275113548) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510795824) (lf 7305793441184017317910) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 981884780365135883) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 7084369473998944649260) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245001371) (lf 828744803935240200) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 8560172043696106668064) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 900822184887795736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505183301) (lf 9150422830154240180278) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 8191020978444014092300) (lf 1892579) (lf 1892579)) (node (lf 3326247) (lf 882809992917844030) (lf 3326247) (lf 3326247))) (node (node (lf 10847144912193109417990) (lf 7527109337371195686940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15638012041) (lf 8412724206189379584058) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642341) (lf 8559964871516177481748) (lf 66528037642341) (lf 66528037642341)) (lf 3342673))) (node (node (node (lf 221195) (lf 7516389387) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 12483166266) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804051) (lf 981901274516242516) (lf 14832804051) (lf 14832804051)) (node (lf 1728691) (lf 828753601236353050) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 954875276826345483) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309023) (lf 837764096207568940) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 8560027915313891016712) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 7305766427282834440228) (lf 3293449) (lf 3293449))) (node (node (lf 35736342749213) (lf 1008926169741606936) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111478853765) (lf 9150485880549023481910) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307497681061) (lf 7674539165976971395084) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359031) (lf 1071984267011932264) (lf 3359031) (lf 3359031))) (node (node (lf 102266125508770) (lf 9150449837458353291292) (lf 102266125508770) (lf 102266125508770)) (node (lf 100344827939109294114947140) (lf 9150503900445091135552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136355080077512) (lf 7010501419716539875348) (lf 136355080077512) (lf 136355080077512)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3162479) (lf 155659) (lf 155659)) (node (lf 1062946280693907620) (lf 954848890426392604) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 9150503904843137646664) (lf 6376005711) (lf 6376005711)) (node (lf 7315693645) (lf 7674755343157132083220) (lf 7315693645) (lf 7315693645))) (node (node (lf 385035) (lf 13690830859) (lf 385035) (lf 385035)) (node (lf 135802505322647) (lf 119860458373196) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716423) (lf 1117018059967430756) (lf 16577716423) (lf 16577716423)) (node (lf 1693419988264583272) (lf 7674728324857902694426) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 102814874558611) (lf 85769423388696) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744801) (lf 8043699245025388494892) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 8781505954281794551846) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 125354795368476) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 8265006138411358617658) (lf 15503794375) (lf 15503794375)) (node (lf 131407277777123) (lf 7453250294686092181516) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473729) (lf 8191264204709729747014) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446959) (lf 109962706092076) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540220488) (lf 8486529204579442917448) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1958118) (lf 855785094336987158) (lf 1958118) (lf 1958118))) (node (node (lf 936845490254872712) (lf 918828887084204039) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 11584834534455804051498) (lf 136354072559706) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 7231754255613330292744) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 909828290536620064) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663781805736280076) (lf 918828887084204056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161584323) (lf 9150611975841031946284) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 5682263784414951669772) (lf 15101206689) (lf 15101206689)) (node (lf 3178785) (lf 7231979457584931782704) (lf 3178785) (lf 3178785))) (node (node (lf 11611185285) (lf 6863008536317934354460) (lf 11611185285) (lf 11611185285)) (node (lf 13490512069) (lf 8486421110491804434490) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 8191210129628363997196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550824083) (lf 125356540198966) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 8412724216084984234060) (lf 1794259) (lf 1794259)) (node (lf 974947) (lf 7674737329858134196246) (lf 974947) (lf 974947))) (node (node (lf 46730922074131) (lf 864793387331960839) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362575917) (lf 8043600165833586163756) (lf 4362575917) (lf 4362575917)) (node (lf 999920078253801626) (lf 7674521149379438624776) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3285391) (lf 8560226086891635212320) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489035404) (lf 1035930175722176536) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021381) (lf 8043645207327418089526) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859747) (lf 7231799293808627335180) (lf 1859747) (lf 1859747)) (node (lf 3260715) (lf 1071961177267748926) (lf 3260715) (lf 3260715))) (node (node (lf 15436406946) (lf 8412553052910864777244) (lf 15436406946) (lf 15436406946)) (node (lf 12175202411205714526218) (lf 7822320312737077985344) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 108807751488355205487820872) (lf 7305604288900155785236) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473749))) (node (node (node (lf 42334217805837) (lf 819740897712504843) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512780695877238806) (lf 116561118134336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804037) (lf 1008922872280514644) (lf 14832804037) (lf 14832804037)) (node (lf 958549) (lf 7674611231267590848538) (lf 958549) (lf 958549))) (node (node (lf 10256524826167014998022) (lf 1008918473160097803) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105565935583414) (lf 7822284272944942678060) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832853197) (lf 8560036922513145774088) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 8560226089090658467876) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 123152819290136) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 8486421108292781178934) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 6051252709085342334988) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 7674737351848366751806) (lf 3522871) (lf 3522871))) (node (node (lf 24741897609229) (lf 8265042150715703230492) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 954868681635692608) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906660555) (lf 6494019607249497178132) (lf 15906660555) (lf 15906660555)) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 8486484144393913319452) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8486457146985404858440) (lf 7449731147) (lf 7449731147)) (node (lf 1941709) (lf 7010456384819777716246) (lf 1941709) (lf 1941709))) (node (node (lf 647215) (lf 14630469643) (lf 647215) (lf 647215)) (node (lf 9076653869361651925142) (lf 13691125836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568218308758) (lf 101166210785318) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16712130745) (lf 8560226083593100328986) (lf 16712130745) (lf 16712130745))) (node (node (lf 102265051635858) (lf 12482723864) (lf 102265051635858) (lf 102265051635858)) (node (lf 141300197630113) (lf 918828889500385324) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457348640) (lf 7674728314962298044424) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522841) (lf 7010555475006696325162) (lf 3522841) (lf 3522841))) (node (node (lf 11476983971) (lf 6715389547731715719196) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 9150449853951027707962) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 7010555458514021908492) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 8191291228506517274698) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 1369155863667154990) (lf 123156845821996) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14027432137) (lf 9150620998433449492552) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913457) (lf 999900282413105174) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812127763) (lf 1008900880973791243) (lf 1812127763) (lf 1812127763)) (node (lf 11584834533905444192282) (lf 136354475212896) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287955625001034) (lf 5682263782215928414216) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 210014640652382) (lf 1071957877122252832) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88521223397517) (lf 1035922479140667416) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 7379535399074901999670) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 6272559594774731063308) (lf 6913040483) (lf 6913040483)) (node (lf 3326241) (lf 8191210149419573297200) (lf 3326241) (lf 3326241))) (node (node (lf 1026915284114751620) (lf 7822239228152575868956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 8412670162993851039802) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870067985174806694) (lf 8781559983183671934988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391821))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 12416491669) (lf 105565599039546) (lf 12416491669) (lf 12416491669)) (node (lf 14698569875) (lf 8486529206778466173004) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 8560226081394077073430) (lf 811059) (lf 811059))) (node (node (lf 10182981044251920580612) (lf 981886979388424203) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 9150404810258172526636) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 7674539163777948139528) (lf 6510321755) (lf 6510321755)) (node (lf 3482023) (lf 7010528450110397169700) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 105560632983576) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 9150449851752004452406) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 6051225687487578062860) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506477) (lf 999906881764573252) (lf 3506477) (lf 3506477))) (node (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 8486403099391829803072) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 7010483405318030360596) (lf 136904835916005) (lf 136904835916005)) (lf 3391835))) (node (node (node (lf 9887797121271134789642) (lf 954848888546885643) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 101717107957911) (lf 126456722931776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 1117009263874408532) (lf 1827027) (lf 1827027)) (node (lf 8121147447) (lf 7010555466210603302938) (lf 8121147447) (lf 8121147447))) (node (node (lf 12215050386) (lf 1026937269984591883) (lf 12215050386) (lf 12215050386)) (node (lf 1581121) (lf 8486367059599694495788) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 7305703361494888349704) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 855785095410728998) (lf 3211535) (lf 3211535))) (node (node (lf 10625756950164884652056) (lf 1117018059967332376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412634141899923931268) (lf 8412670160794827784246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044961022799544484) (lf 7010483400919983849484) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473723) (lf 8191291221909447508030) (lf 3473723) (lf 3473723))) (node (node (lf 33538124849165) (lf 9150485866255372320796) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 981890279399964736) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040878251) (lf 855785094202769428) (lf 16040878251) (lf 16040878251)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 8486511165991677591580) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 8412697192288196706376) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 7674566193072293806102) (lf 15906480301) (lf 15906480301))) (node (node (lf 1450125) (lf 15435874315) (lf 1450125) (lf 1450125)) (node (lf 12953526455) (lf 125358553464916) (lf 12953526455) (lf 12953526455)) (node (lf 1843401) (lf 104465953628222) (lf 1843401) (lf 1843401)) (node (lf 16712016057) (lf 828753601639006240) (lf 16712016057) (lf 16712016057))) (node (node (lf 119859250946194) (lf 14227767320) (lf 119859250946194) (lf 119859250946194)) (node (lf 1153027620231053472) (lf 9150539918246993887276) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025212113) (lf 8560181037701221892104) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 1044936280029069354) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 7527046286976412385308) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 8265042167208377647162) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 882806691430170636) (lf 131407143526599) (lf 131407143526599)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 1499315) (lf 136350985551916) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 8412670172889455689804) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 7305766419586253045782) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 837769590141796363) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 15435956326) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350171) (lf 7305577260705321746440) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249018081) (lf 8191210140623480274976) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 864791188308672536) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 7231790286609372577804) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 8560172052492199690288) (lf 3211559) (lf 3211559))) (node (node (lf 56628540203047) (lf 8486322014807327686684) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 8265123232001670463546) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 7231799298206673846292) (lf 57731273498697) (lf 57731273498697)) (lf 3211601))) (node (node (node (lf 1188989884648439812) (lf 100059182202891) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12349374612) (lf 119859250413626) (lf 12349374612) (lf 12349374612)) (node (lf 12544308438262509879316) (lf 1117004865827897420) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023635) (lf 6272613645666841002010) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 954868679756480523) (lf 10537312389) (lf 10537312389)) (node (lf 4362592303) (lf 7822257251347178405932) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 7231844327605877866504) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 8560081973902582349860) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 109958679560216) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 8265042165009354391606) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678058756990325784612) (lf 828747003226963980) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244337) (lf 1044943977549987910) (lf 3244337) (lf 3244337))) (node (node (lf 102815948431523) (lf 8265006121918684200988) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 8043699256020504772672) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093924) (lf 7674566191972782178324) (lf 136355080093924) (lf 136355080093924)) (lf 3539291))) (node (node (node (lf 13758603405) (lf 11543085063) (lf 13758603405) (lf 13758603405)) (node (lf 101717107859607) (lf 116561655005256) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023647) (lf 1026940569324912730) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 882806692369694746) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 119854284357643) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047702560) (lf 7822320301741961707564) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 882806691161735176) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 936849888703545382) (lf 3326223) (lf 3326223))) (node (node (lf 15100813469) (lf 100066027552796) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 981884781841825846) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 828752500785184780) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309885) (lf 7674737355146901635140) (lf 3309885) (lf 3309885))) (node (node (lf 90673421238059478307602444) (lf 8412634117704157593628) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132676) (lf 1026926275673751616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723248810) (lf 7305766418486741418004) (lf 130857723248810) (lf 130857723248810)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 8265096193911231774748) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 8412634141893413404744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 7674728321559367811092) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552966797) (lf 13422362631) (lf 112711552966797) (lf 112711552966797)) (node (lf 100617327796375) (lf 13422690376) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967005383) (lf 1117015860944175200) (lf 14967005383) (lf 14967005383)) (node (lf 2023607) (lf 7674701303260138422298) (lf 2023607) (lf 2023607))) (node (node (lf 85231410240267290920763402) (lf 918820090991050776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389089) (lf 900814490990870572) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756454942) (lf 1071957875511640072) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162391) (lf 7305766428382346068006) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 116558702215196) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 7527136375461634375738) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798886) (lf 7453232280287582666764) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375425) (lf 8560226106682844512324) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106663500726404) (lf 3252619) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449600047) (lf 100067101294636) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 8486511190180933402696) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 7010510428015306260502) (lf 7449927759) (lf 7449927759))) (node (node (lf 1450145) (lf 819749693805658123) (lf 1450145) (lf 1450145)) (node (lf 1531963) (lf 125358956118106) (lf 1531963) (lf 1531963)) (node (lf 16711852233) (lf 5460866824533992112136) (lf 16711852233) (lf 16711852233)) (node (lf 1711431637323710524) (lf 855785095008075808) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15944730714125) (lf 917528) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1008900882047959084) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 8560289124092278980616) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 855785096081817648) (lf 3473693) (lf 3473693))) (node (node (lf 11611185315) (lf 8486276978811053899804) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874249) (lf 7822338323837052616762) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143297191) (lf 7305766414088694906892) (lf 131407143297191) (lf 131407143297191)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 12282388643) (lf 116560447045686) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 8412697194487219961932) (lf 14698586323) (lf 14698586323)) (node (lf 13577312604388730732592) (lf 7453367393773962166294) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 14161240211) (lf 14161240211)) (node (lf 4362575931) (lf 7379517379178834346028) (lf 4362575931) (lf 4362575931)) (node (lf 120410684874907) (lf 7010438362724686807048) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 7674737335355692335136) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 918836583665713176) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042054213) (lf 7379562420672666271798) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 8559955859918876213260) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 891817192172601406) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120685952352403462) (lf 7822257242551085383708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 1008908578629353530) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129454227529) (lf 6051225691885624573972) (lf 62129454227529) (lf 62129454227529)) (lf 3375445))) (node (node (node (lf 352267) (lf 10469212167) (lf 352267) (lf 352267)) (node (lf 11437260579116744491030) (lf 136351925076026) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916741) (lf 9150566961834990714964) (lf 14295916741) (lf 14295916741)) (node (lf 135255098540210) (lf 8560036932408750424090) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 981896874993221639) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 9150422824656682041388) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241755165) (lf 828753600028393480) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 7674701308757696561188) (lf 3326217) (lf 3326217))) (node (node (lf 53328528793629) (lf 1026940568519524376) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907571875973) (lf 7822338321638029361206) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 8191048000041778364428) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408183) (lf 7305793463174249873470) (lf 3408183) (lf 3408183))) (node (node (lf 1417261) (lf 7527172387765978988572) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 8043735284817523802176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960227) (lf 828753600833699860) (lf 16040960227) (lf 16040960227)) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3244399) (lf 286731) (lf 286731)) (node (lf 1062946280693907596) (lf 9150539909450900865052) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 8043735289215570313288) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 8560199058696801173524) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 14227767303) (lf 647179) (lf 647179)) (node (lf 135801968320663) (lf 123158993305676) (lf 135801968320663) (lf 135801968320663)) (node (lf 14966907031) (lf 1117019159479058534) (lf 14966907031) (lf 14966907031)) (node (lf 206716307161204) (lf 8560172040397571784730) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120407060603027) (lf 1116978477548142616) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288670369) (lf 8265060173910305767468) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690051105) (lf 8560145008904202862600) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326231) (lf 8560172046994641551398) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 126454307012636) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 8412580091001303466042) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643271) (lf 8191120057635816423436) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506497) (lf 8560199086184591867974) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446957) (lf 112161729380396) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078771788) (lf 1026930673720262728) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946281) (lf 882806692101259286) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 918828887084204043) (lf 1204243) (lf 1204243)) (node (lf 11584834534455804051482) (lf 125359358771296) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52233044189211) (lf 7453115184498247565320) (lf 52233044189211) (lf 52233044189211)) (node (lf 17181802716) (lf 936849888300892192) (lf 17181802716) (lf 17181802716))) (node (node (lf 85837127663780156267462668) (lf 981879282806915096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235326147) (lf 1035922479812231212) (lf 15235326147) (lf 15235326147)) (node (lf 17248821409) (lf 5903624713299868942348) (lf 17248821409) (lf 17248821409)) (node (lf 3211553) (lf 7305766433879904206896) (lf 3211553) (lf 3211553))) (node (node (lf 15369347237) (lf 7084369465202851627036) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147973) (lf 918836586081779770) (lf 128106595147973) (lf 128106595147973)) (node (lf 8781695141208057757862) (lf 8560145011103226118156) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244363))) (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (node (lf 12416606373) (lf 126456051843126) (lf 12416606373) (lf 12416606373)) (node (lf 1728707) (lf 8486511192379956658252) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 8560181045397803286550) (lf 974931) (lf 974931))) (node (node (lf 46731190542357) (lf 864793387331960843) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575901) (lf 8264961094718503436332) (lf 4362575901) (lf 4362575901)) (node (lf 990912328639266970) (lf 8559964864919107715080) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 102262098051096) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 8265006136212335362102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 7453160222693544607756) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 891820490707484740) (lf 3309867) (lf 3309867))) (node (node (lf 126456052375714) (lf 8486340029205837201436) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410282221763) (lf 8043681241621995257920) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282160193960349040712) (lf 6051252713483388846100) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490133))) (node (node (node (lf 9887652997285959254020) (lf 837755296490422283) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11437512784544503480342) (lf 119859653066816) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295802005) (lf 9150593983432754987092) (lf 14295802005) (lf 14295802005)) (node (lf 2023543) (lf 8191120065332397817882) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856673923078) (lf 1026932871938015243) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12886466746) (lf 8043645201829859950636) (lf 12886466746) (lf 12886466746)) (node (lf 14832853149) (lf 8560054936911655288840) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 828755801064947750) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 1117015860944044056) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 918834387058524214) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 6125039685380314759180) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 8560181067388035842110) (lf 3359035) (lf 3359035))) (node (node (lf 33538393350181) (lf 8412616103305648078876) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 8265123235300205346880) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906660523) (lf 7010555462912068419604) (lf 15906660523) (lf 15906660523)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 981870488190664732) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 954873079682203720) (lf 6375989319) (lf 6375989319)) (node (lf 1941677) (lf 8191048005539336503318) (lf 1941677) (lf 1941677))) (node (node (lf 9961593105864873558022) (lf 15033171975) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 9076626847213796245654) (lf 136353133035596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843413) (lf 101166881873968) (lf 1843413) (lf 1843413)) (node (lf 17249018089) (lf 8781587012478017601562) (lf 17249018089) (lf 17249018089))) (node (node (lf 119857237680274) (lf 12885426200) (lf 119857237680274) (lf 119857237680274)) (node (lf 869299194036617376) (lf 9150503889449974857772) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944728738600452128) (lf 8191237149027105013768) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162395) (lf 8560081977201117233194) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 6862963500321660567580) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 7527172404258653405242) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 7453277316283856453644) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 8560226109981379395658) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 12953460909) (lf 125355869110316) (lf 12953460909) (lf 12953460909)) (node (lf 15101206733) (lf 1117002666804641864) (lf 15101206733) (lf 15101206733)) (node (lf 62129856716849) (lf 1044936278686892054) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 1026915279751708683) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 126459138850916) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287955625000986) (lf 5903624711100845686792) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652350) (lf 7305766425083811184672) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506840682651) (lf 94565516541976) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 7527109351664846848054) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 6493920523659648335884) (lf 6778806339) (lf 6778806339)) (node (lf 3195173) (lf 8560145030894435418160) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 8043600157037493141532) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8486457139288823463994) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 8560226075896518934540) (lf 1908841) (lf 1908841)) (lf 3457357))) (node (node (node (lf 1122313) (lf 85763786211339) (lf 1122313) (lf 1122313)) (node (lf 12349489316) (lf 109963645616186) (lf 12349489316) (lf 12349489316)) (node (lf 1744981) (lf 1026932872743518284) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 8781695096670051434518) (lf 679987) (lf 679987))) (node (node (lf 10537312403) (lf 1026922976333217803) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244535) (lf 7084387488397454164012) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 8559982879317617229832) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 8560054952304818077732) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 1116998268757737496) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 7527172402059630149686) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930162274341) (lf 6125012663782550487052) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522861) (lf 1044942878038360132) (lf 3522861) (lf 3522861))) (node (node (lf 90067113590792198824411146) (lf 7527136358968959959068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860459299010) (lf 900825486107148352) (lf 119860459299010) (lf 119860459299010)) (node (lf 128108608659657) (lf 7231844334202947633172) (lf 128108608659657) (lf 128108608659657)) (lf 3440987))) (node (node (node (lf 11610988677) (lf 981870486713761803) (lf 11610988677) (lf 11610988677)) (node (lf 105015777091751) (lf 12885819456) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 8412724223781565628506) (lf 1728711) (lf 1728711)) (node (lf 974951) (lf 7674638252865355120666) (lf 974951) (lf 974951))) (node (node (lf 18143619768341) (lf 116555749425163) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356260913) (lf 864785693971841068) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 7674638242969750470664) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 882806693175001126) (lf 3244303) (lf 3244303))) (node (node (lf 10625756967207516225564) (lf 1117019159478976536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670170696942895236) (lf 954863184077553718) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062975421309026468) (lf 7305631306099873546252) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506491) (lf 8560226103384309628990) (lf 3506491) (lf 3506491))) (node (node (lf 90673421238059478307651620) (lf 7822338307344378200092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 8412724209487914467392) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040681643) (lf 936849887495585812) (lf 16040681643) (lf 16040681643)) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 1008892085954936860) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 8486484168583169130568) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 8560009908611962896406) (lf 1957999) (lf 1957999))) (node (node (lf 1712269) (lf 917511) (lf 1712269) (lf 1712269)) (node (lf 16711622839) (lf 126458065109076) (lf 16711622839) (lf 16711622839)) (node (lf 2040033) (lf 114361558278224) (lf 2040033) (lf 2040033)) (node (lf 1153058410315186360) (lf 8560036935707285307424) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286173) (lf 14630469656) (lf 1286173) (lf 1286173)) (node (lf 1153027619828400288) (lf 8265123224305089069100) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321425) (lf 7674755336560062316552) (lf 15101321425) (lf 15101321425)) (node (lf 3293467) (lf 1071957877793341482) (lf 3293467) (lf 3293467))) (node (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 8412616119798322495546) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 909828289194442764) (lf 131407143526567) (lf 131407143526567)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 1532083) (lf 102266795671606) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 8486457149184428113996) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 7674701301061115166742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 864791188308672523) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454634) (lf 136354877866086) (lf 104466155454634) (lf 104466155454634)) (node (lf 121510733373595) (lf 7453151213295266594824) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 8560145022098342395936) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 900819985864507416) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530236715075) (lf 8412553067204515938358) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876195) (lf 7305577262904345001996) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 7674737344151785357360) (lf 3227943) (lf 3227943))) (node (node (lf 10846928735012479320070) (lf 819740901605031964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495625) (lf 8412697184591615311930) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642343) (lf 7305586274501646270484) (lf 66528037642343) (lf 66528037642343)) (lf 3244369))) (node (node (node (lf 1188989885655097350) (lf 102258473893899) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 8265123246295321624660) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023603) (lf 7010483408616565243930) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 981890277923356683) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592287) (lf 8043618180232095678508) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 7305631303900850290696) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 855785095276511268) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 1008918473160097816) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 8412616117599299239990) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 7010456379322219577356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 936859785516154954) (lf 3260721) (lf 3260721))) (node (node (lf 11611234467) (lf 8412580074508629049372) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542600) (lf 8560009907512451268628) (lf 128108541542600) (lf 128108541542600)) (lf 3162463))) (node (node (node (lf 13758734477) (lf 11543085067) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669479) (lf 119860189937736) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826967) (lf 1035947768579670106) (lf 1826967) (lf 1826967)) (node (lf 2040055) (lf 909828290133966874) (lf 2040055) (lf 2040055))) (node (node (lf 1261025489527685140) (lf 123152819290123) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11806208975238779502624) (lf 8043681230626878980140) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510338139) (lf 891813890416492552) (lf 6510338139) (lf 6510338139)) (node (lf 3178773) (lf 999900283486847014) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454621) (lf 102265050841116) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027628456416746422278) (lf 8412724203990356328502) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029942616103) (lf 7010501415318493364236) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244351) (lf 8560181070686570725444) (lf 3244351) (lf 3244351))) (node (node (lf 97318390292645) (lf 8486421093999130017820) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1116998268758130752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723052202) (lf 7453340371076686266388) (lf 130857723052202) (lf 130857723052202)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p39669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c763a6871c8eff1f943c1473f8e7e209c3bf510996760b645a6510782ba1d0a38bc8370e2d441603181f1006a01ba881c0b101ee03aa379c18d0369025e04b86370de620dc3ac82348df31be404b51018e7601ca87fc9ad05b62702382c8110e0943f631b842ca1f728ac16c8a28a1f31b3436e46d1809e01a436890eaa16f42dc0bc506ba0d6025a825c21d209543de3cf87ad90721eb2836c04f012e1bcc41b86dd00ba001c86d47a1812e41b407646f7812e1bcc37b8837104e1b743d0805b00120dfa87ac0970de61bdc41b88270dba1e841bf800900b943ce42686b4a1e3098c3a150ef805601ca875c409009e0c9c87550ed809e43ae1ce8380a1cf439c04b50e98f7610b2873c6f70dc2017237ec6fd012d439623784aaa1c7013c07d80eca18f144486350e18dc21efa86fc35b0aed42e607d90b8a1bb1bcc04b50dba09e070286cc0e108e5208e41f88230cb1435e16c8a3ea1a7013c86950d58dc21d7202fc04f00bd434e0178058a1a303ec10b8742a0eb0be411a50598a2210c23a1c04f20ea1f943a181bf0026001c82c5075809e1b943869074a0d741ac0e2478190221e0282ec09720ba05e2867c2e1119d4336384871a8e9f1f943a74799904e1e62865c0b720a143261de83728f4f1e143d3473b8e76025a37ac6f5012d149604b85250855431e04b84310a4b149437950c5a1660c0a861d09502e5418e0c69062a183013c037805b217f1b8437641d780ce075a854c669215142f616382d905f542ee4268771907e1dc285cc04f02a205cc07590b78e121cc23a6c8110e9942d63e287850de142ce416878a8d9f1b3c3e250b18342096a346c68d215f1a9c415883f107942b61c684948d1f19a434746d78dae1f3a855d0050a2942a6338868ca14f081c0a65033909a1f5641f87d48edf1d243b7884b206520b6417882c8df71bec04b50a581960962851c6690ce21a3e347843f09ae20ac22e87c9907e1f22850c413208d409e17d90270edd427e0bf831ca13b16ec7e5474984760b8415746c783b2025c36387488e8f20dc3a3509b8bca16b27fec03d1ff9426617a8234a12f209c39f50958e621b8641386e0a11b014c846509381f605ca848c051012e41b4078508f90961dba838c74920e208ca846c02d00b11bae41c86eaa08b4114119508b90921ae27e7c669205e21263538fcf109142267d987f2a0ef019c029818b20ee0764843c73d210b20e43a4506ba0d61cfa841c17f063d42060299076a0cf053c091809700e21cee37988370dd11b463d386cf812e1b4437e46c58e761d0c36286cf0dba1e94833507f8dee025a833d06700b941f604b83810dee41ee41387a0a0f31d0c3f287a4a0ef062c0e0507580b20014075507380de08c4375907190721d6a837d06d012d41a683480968e13209c384506d8e1241ae41386f6a0d31be47fb80ea8ec31b3c3b0506780120e02383c8370e0d4196028802f01f6410e02c809720861b72831c27703954186408871ca0ab415439d47b182ae03aa3cec8370e751c6641c87188d9b20dc3ce46c790721bd2005c1090e321c7436386cd0dea1ec404b800b0795417e3968174a0bb410c396505b816e03d2385c70b10221d0282cc0eb00b2415e3839055906e1b72397c17301a21c0639788390e01414e3678742a0a309e407a504f8e86025c36786faa09b0efc030504b831606fa824c0bf0239411e1189045812e1d64821c8370de5410651d85bf147140fe0c681caa07b06340e6503b90a2207632186d58daa207281cc2d51f7319c435b8fb50d151db63388fb88db31b643b65037832e066433346d78dae20ca81ac4e102da1452819c78705f940c603e84068db720a436d8849205f19c435c46d3905a1b4c3c582faa05b08f412c502b8fda1b5c3c782fca0533fb401350278db61e1a812c78720471b6c424901ea043063c02181b4a03f19e435c476590961d9280ec51320371f2441f87e8a03319a4347501789da1aba412c8250cb11f2e41787ca8fa71f4c42587228e271b5c3895015808e06d2809c7db0fde1dda808c84b0fa5403e369876904d5403627b861906d20ff2805c61509da0f4c1fe50098d6a1904424884b102d401e2899005905a20bc3f550038cf20b6c13450018036008c1b941918322063c1624fff891e121c0644ffd878a01827fdc33107ad3fe634183909fef20443854ff58722163c2cc86669fe708fc12b4ff18c0e19ac2b08fef8d4e1fdc41788409fdb06440c986669fd713cc201451789fe145a3efc8370fbd3fa605b80e49fcf13cc2034fe58c3a1aba7f1c42b1fc31e74292c8370f751476292851d0d5d3f6e1958fda9fbf0eac7eec32907213f6e1f683d69fb3113c22886651faa095a7ebc6a705f620f441f87889fab06cc0d580269fa713ec3574fd18d4e1f4c7e7c84b10753f360ca81e49f9719a4346855b1f9320ac3fac83f0fe93f1e0fb8fc58d4e1d4c40f88429f8718747e0c4f30d5d3efe2d38fa09f7b135425b4fbb8cd219c42d885b50b6e187c7dcc68d1f6f1adc7dac8291f67212c4244fb1818e045a7d7c6610cba072c2d84fad8cd23eae33a868e97272e4c16382cf13a12e4e4f182cb17253ea6224844b004d3e9e305822f0c8d3e9611d82d71f470b1c1564fa1832a074a7cfc60909be0f927cec22f0c1607da345c6690d153e6e212842918a5) (ReplayFast.packedGroup 6 0x4832911c33107210dee90d846286e30dc400f837aa4431df436a8646a43f0cac1b9521d8cc615da90dc7cf1079486635e86aea42f13fc26a8514a42b0f4c8c351278222449a909c7c90fea1564329845aa423138c1a483e8a41f111c239520d85b20ac2905c1af04b5482611f825aa40313b4338853f07a6132490085faa40f0da423952058d0e1252901c6870529480630f84fd0d6947fe33085730ae2012c1968372a3fb13f481751fb86d215da8fcc23f23ef078416251f589fa132a8f9c7cb0ee547c629f85faa3df1b040bf831aa3db0b5416051eb89da0f4c26451e989de479e08884caa3cb150c01351e389fe12e28f0c7cf106640628efc43f0fae47763e5845ca3b719c480c51d98fd21fac3e491d7905a11743279018a3ab05c428c43e7884e18241f351d381be11ca8e8c5430a82009a8ddc4e12375473e22e845b01960cf40a6840702c6107428c51cd888e13228d7c4d7235d472e85982fca39320b47d651c781c2096a0fcc22f03f147160f085fca387078415f51c183c246fe11f82bea37b01a4031842707cd46ee0328063059e46e60b7812ca36f1f5c8dac82d203146ce36086aea36308ec17082b4a35f10fc25d51ad85760bca720c0530f4a41ec829907f001e070270bc4ed099d385670a81571c81385670b8e1502be3a2270bc15d02b2058470b4e4182b6056472051ab8dd61e7a8d4c327073e469e1c090f9a1f2017241cc03300a2469441c87070dd14696094806ea347086417c82e6a34300c41d2805ca33f15142fd519d84320be437d877f05cd466e27a814ca33343e402d5197817e04528cac61d0809464e2618fb0a3231514316518f8c6615f4315518d818a08fc08a518b85f2054c861518982ba098c0755187889a13a428484c8a30b02e40998114a30706d41208258a28300dc1f18072a223184c8a04f95822a046406384c89f1b15348884f8b9f1a103420b8f8a9f1b3e542058f8ca30316742d18666a2ff13e4357517d866a0ccc333517b8f4e0dfa82ad055038145e68688372a2ef0c54357517586221aba8b9c43f096945c60c390d320aa06fa8b7c23d04ad45b615382f2a2d70ebc1c85169881a1fba8b3c02b00b1459630a8600a2c718547e9505f8e0e417a8b0c53f0ae1457e27b86aea2bb0bbc8adc2f1048a0b128acc2090c02198c12c515781ca02ec12b51558c5a1514300515386460dfa8a8c62b229f1e143a2514da1a20dda8a5c02b0246430a8a4c4e30d4d451e0e080170701451614682850ccd450e10b857f0c6a18aa8a0c53f0c0144fe2a285b0a12b42540ba513d87c601c289dc25f05d544e61e08060a26f1a7415251358d3a1792899d08f104144c61948372a25f00941ba512d9fda06d2895c00906fd43a63f790e8a25303b48668108a24f08fc1625125854e041a891c6e100b944862c0911f86460e0288ec6170419446e3c886a6a0e3085483881d8a233181c40551038f7610aa880c6150d5d43be30c8fd28f631c1c3d850ed854e0bd417550e386520dda86ec6a721b71e4417e50d1865e0cb433350c182b61fba83cc05920ae1ec239cc739034541de41e87ed0a2541d63a08ff701e141ce3a59097209541ae07d87b0a0cb1a742f142998d0e0a4a148c2910cbe0a6282cc1c520f20e027cfc0b501e1002e034800a9f3b018c839484b80c64402423c05321b52116029906a8da3104436846c580aa1b12421c15120c921062069058907f086483a483b80c6430241cc151220520de0a890e2905f05448684827881643b2412c06321dd207e10e907680bb013c02e4059809e016202dc04f00b51576335855c8abf19ac2af410780ca041a0dfc053037d01ce031807283b3019c0ec410980ca0422085c06502150e0e02a8382870301541c0406f80c601ba1e6c06907990dfe02a837e870f01541c3438580aa0e120e1c0530385071e02981c68383014c0e041c580a60712078c05101e103b602880ec81df014407740eb80a203aa1e5c069079501c6031807080eb018c03a4815884e3e7a22fc66d08bd118e336846288c319b4230445d8cda11720edc06703b5116e336845a90270b347ce45618cd615822acc66b0ab1156e335855a901b20bc4124801905e20023b4c82f0ed11c4641787108fef20bc3fb480b907e20ea3dac83f0f691d4641f87508e4b20fc39246c9904e1b22403c827100d1ce641387388e07209c38147ef906e43723d5c83710191e4e41b87aa8f231e4c3c847798f261de23abc7930ead1cae3c9872a8e2b1e4c38a47ed8fde1fb23edc7ef0fb51f3e3f787ce8f731fbc3dc47298fde1ca2401c81f10051ede40f87b68f53207c3d447f9903e1fe232cc84b0cb11ff642587fc8f0b1e1440a47e78f0a202a3f2c7850fcd1f163c287c48f371e143cd46cb8fca1b2a408c7e5102520263f2880885a7204416947e390221f8a399c8110e651e5e41c87968e6f20e439b46a7908e1a9a41ec8450d4d20ee41e86a6904320ec353477d90861a9a3bdc8410d4d1966410865885a71dec16946cb8efa0b4a00cc6cb00311b263648018a187013c86151178556056410f82e6a097014c82547b1816a01443d85113829e444a88ac6190d5d430e8618058a22701940598121020d44462a580268ea7207c3a94fc18d823f02887c21905f208c2886c1f10345442e2858783889a133a3a6c617041d)) (q (ReplayFast.packedGroup 6 0x482417553a189f24e4a7bfc22f059a0c0a7becf7d07460e947c84f7d9efa0e9c7bf539f825201c29cec5712737198423953998b02085c72083870022005c994539789564e5627b9393888a11ca9c8ccdd19c20e5466f4ccd872a33329b3c39b26cd4e3e29585270d5d4e36131882ea12b03ec84a8058a7171a0c24a538983e201ca9c3c53d0ae14e1639687df0a0d4e0e3d683cc8d9f1b3c21753818dfa4dfe3f28506a6fb061c0df45858c42161236bc6d721514dee31082db24f54de6332865f09294dde10b93758fde1e8436e800500b14dce0c58846a1030874840537183aa3e929b7c6db21511d6e39b875a9963347c1ef8cb0a64b0444992536d89ae4a8a9b5ceaf073a3aaa761cec1073a3b0a91bc68b246e20a29b4c7a320f63fdc83f800d01d94d9e1cb8d14a6cb14f42b950f18bca178c29e8576a0cf019483345b3844643c22d7c5b30cb616ba9b1c1511a5538be71780fb1d5139861d283991eb935de1cc8f529ac3358473081271aed358609481211ac14d8638380eaa6bf391407d8ec0a40f111427b9206a6bb19c435a535b87a617ea837c263044641ba9acc4c50a154d5e30e8087080d4a1616c902ea1b313e486c4cd1864e0f2a65bc157250932d627586ae995732a465b8ca7024632d2654cca91956049c6684ca98252048465453559e9e33fa8d3c017000e469a9a9ce4f01f63b2265dccbd072a32ea7a7c39d07463d3a9a8c6dd0d9a0dfa9a7c60725890a8634082a125ad4d361ce839b1a4d4d2e33f869ea693186c35753478cfe0a8c96b5345a1a61b740de87eea68743541194cc581ee33126dcd34301f603f46dc53439ba603e470c5075a0ea071a9a0cccd01ee330299fc4ed22014cf607d8eb0a6770bec99cc79110a94cde2778111028d370e07d80fd1b854cd627786aea66703ec75553318c3606bc997d21d04ad4cb629e85b0a6571b8c3d1839d06fe002402d51a382a6468a994c217108d1b1636281c0a64f1984332819ea64b09141605323830e4c8611281c0a24710ac89187bea09b00fc826531f86560f5a98ec21b20fd130e261811ca63740dc0e553198966042a7cfc1571f3d4c5e028815f0df54c5618382bea627113c19c8666a6230cac987c049004d4c362628ffaa61708740e3530982724892983c15d01e144a60ab80b5024203dc89452b1a56218aa982c1712607472c85453018f961e2a97fc82b0fea15623e9c7d302594bf6339868aa5f7111497cc6870ccd4bc630692f0a5ef00ec03052f589ea14c2979c44d0992488c24a52f1868a17242ac44598ca611642af52ed85a24bb2977c3d308094b3e29e92cea43f15cc2b8804b243d4bb6308806d25d71df43db83eaa5d3090c06d825aa5cf135427f84b4a5cb1874043820ea5c70d5c1b38026a5c30b6c93552df808a022296ec2290c854b6e2ef92d6a5b3339c77b83991df1206e3fb881aa5af1afc34f5055a0aa017296ac66909c24aaa969cf1d1b4607ac79552d189e61b0488052cf8bae15c2966c5730cc6095a965c1f11b11354621286409a9b4b2c6a883db1a994b2e1ee83df1c91452e0a7914aa593109c83b52c78cca0962962d25d0a293eae3348faaa5873ecc35b52c18196118295fc7cf08b54af627d8402a577187c35b52b990164ade41590a8a56b1a9c3bc8748a533186c94c52b39e2a07c46c552b190221bea957cdcf024634c23b6c66905c21db2956c6a70e5604ba955d1b50ef54aa60f681e91b294a9e6bf81eb1db54a96179831ca15f137485751d78ef620b48ed50af8cd220f43bd87cf23ad3eae8578faaa54710fc22e52a181ce09aa94fc58d0ccd4a763be86d50c81207640e877ca5371df43fc8558a35310448d45299835e084236cc26b0db21a2a948d1550bfd403e42486b68c8b1df436a86449b97198c12d4d759aea372a6eac675253135d69488dd5024e35d272fd00f109d372e6e58e5ea53309ac80c86d98db220d294bc10522660aba94ac4ff096d4a4e36b845ca3bb47743bd521ba436116a346c6690d19372e6e581291abd4a4609081231a754a3e0ca81cca51b415c075528b953a2a2c1a28a7ca513066c0ce8666a50f1f543f48514a2d70ca48b55285816a1e82941c06908261fba940c22302c241fa93fc18703450a1614280f4a4fb0aec08a527b8cee1ada93cc1ff24ef063c0f25275804649347d480e4a4e717242e28c32a4e3181c919526f8b7e170c2dd8c2ea4db17142b08fc90d1549ae16682fca3cf11348f3526980964532933c3dd07b634f2932c2cd045e3f5a931c64323331b5441850f9a3320dfa328c0a90136350a137c40b073a43e41c2426784ce19441374deb842e086c6f552618b4e074a377d0610dde01c2870d0e10859497e85f806ea4bb1fb441e525b8c2a17f292cc0b1016a34b2927c25f060e493a92bc0c502391e8602887a0a4ab055c08390cd01d9494e0f5818b03ad49460258026a49f08fc176524d8a8e492e3428666a49308dc30e807f041d491e10a818903d20762922c4190afa0e02921c637046941be0a8906f01dd490615d82eaa47f0aec0f2420b841604fc12d523d85d2091415f523b85c23eb47da86b8a47313ec043814ca46f3ecc35a5235938e0b3c5c452338a6a156a918c5870ffa1fca917c515245b1fb4429522b8d7e1aba914c4f12365489e22684caa44b02e408a520d858e) (q (ReplayFast.packedGroup 6 0x53c62718c50a9df28d41178a70a9db06342d850f3901643caa75d4cb23325142a74c41d09fa144aa73c53d29c5537e34194dea9cb14f42ba54e3871a51b2a70c4fd26b9537e1c685b0a91b05c41814c3ba91a30ea803d0072031537621f8fbc98bf00740128372987730ec26f84d5187130ee61d84d918bd536e327921aa49714f492554d99802137c6085295887e4a52a0fc4fb0c32020ca0f473f8cf21ada173c73f05cd117e36b845e98f7137426b8c7aa9af137423154d5a9a20afa633c4d518cd441e111826301f2441a955c6692555534e16094d18496093401354cf828e026c0a54701813e1012069c0d30e0205d2964c4df25914cee99d86b6a99b498c85454cb8c4216fc320544f8c32513aa64d45f05b64ceaa63c103097553160b692c4a98703d424a52ff89c24bfaa60c60f255152fe34285490ccd52f6a5e8c7b09b62882a5ec4d509c22862a58c6610cba52c2a5dc4f701060dac20354b98846144aa5bc4d5131152d64ed84d513b952ce12292faa96307242da50aba1564062a57c33d08e552b60248374a37301b48dc51d78cd2475aa55c1dd042152a63418666940752a450184df144152a627384e118a5409681282fca0470b6c7d694631052143c81154a5a94a137c27089fca94f139c4c554a5989a139c50d54a389d6111c025804708e5528627f87d7109e478c8f6d02f020647b2a4fc2db1fad527658c84d516351b4e369868aa937401c85454998c1e202a95fd2bf0ff540c627d90308373014c0dc54978c1a0d2490d5495868e116aa49c04b06ed524621f921aa91f0d24909548d89ae138c26e8c44a91719fc333515b822e456c1615479a8f21fea3fec7fd1051427629a8673213947962bc857306da4792a44c685052d4efe19e93bea90f131c333521b8cda486aa38c67328e102260218088a81b13bca065485848a0ba41605483887a1172503cfc503f50fa6036883d0f720fa24fbd483290a27dc26f8a06a90b13842738c3aa907138c26e84e513f552065ed84e713b151fe0b790dca8fb0b6c17e547b84520832a3cc7cf08c551de90992b6a8eb040c913547388aa044c265445988b2116aa38c5bb0d1551be30692a8a8db1a0c2d550dba1b621528adc11722b53fbe7f7855a92d705bc0b5896aa8d71a0c2da5469820a27baa33c5c50b9227ca4a9c95313bd474e27b836b23a5519616b9428a8c70b6ca1454458c0e5112a30c44f004d43168629018a8bf19e416d86b6a8bb040c0a5545b8c9a1a2a8e7c4fb105620cc3e487ed239d516623094578f9e1feaa2acfd1235d514e19c832b0ae146de33891b7287d508e2df94412846213aa28c5bf25f9513e1af92cea89b18842df8fb8a8970a54a24c0bf022d511e2e28642a88b171495c5443867a11828efd1df287d4e1e2ea9386a88319dc31086b4a87f10fc973543d804e0934a1dc4510ccd481622880f3240950e627f936ea86f17249b75435819e1a3a8f0d1e108c550ce11b8212a00b401485446db8db640622ecc5d90b5950c61af8576a85f012c203542d886a50ae1b08406a853472c7d6542786da50960d88576a84720b485454218c4249eaa0fc36d080d50760b7925ca837181c35354198ce23f2aa0bc82b0d15254e0b68952a5ff05bc09552ed89ce4bb291dc6792475480630a9200a46316e491852a98b764bfa2c2c6770b094a9e95492a6a63b018c98e528180a64a028c7c419231d4fc620e93f0a7a7185c9e95389806a4e229b3c39f26cd4c660ad9318a5df13b4977527f805e49fa939c5bb24e5495605a9254a34b00cc8d251e389aa478a8dec609237920ee015883a8a2f135428b540f89de503aa02c4eb280950060cb9400879710241e5539f80664e7a9abc4fb26ad49c62dc9270a82b0b6c80f51e789de479aa09c0bf01e947c630991f0a7a316449e854118b061b12a07c1110999503608884cb0cca0b12a05c4270a25502630b8613116d501e0bf92f4a80b04449f05403848a0a4a37bc6f70006004487c540184e6073a9ffc18d039d4ff63f793fb80220dfa9fcc6070ab14fde29f86130ae54fd6323919921514fce07e802d2315469e11f82c0a21f07a488746c5a34e1b12985c18b261548d691a82c7059627624fcc4d709ca138c4fc53e98b8e4fa2645c5c70b82172c64553f1873a3df29f7c6850a7a16aa9f6ca890b7e2a129f5ca8327d3172c55d53e786920d1c53d53e58b72171c2e28c34a4df30c49378c2ca4bf00ac92f44c3818e130a385c70b01dd4f8e0c781b4a7c3111c26553df8a92009a91bc671246d0f2e19283db07954f7616282f2a7b716541c8525fa4be01629ecc0c7098e047201cc039074215541a853d7817e41429eac6150a960f442fd53d383c20832918c53524e2188491853d18cb619849e7d03703994336866810aa79b1cdc39e53cb8646102c8a086ed20f60dfa9e4c60d0ab14bfe339853525fe1a2a9e3c60d1f954c862c19320a78b13ec0a653a582524e929e1c23d04b54f0627b8472a77f10f422d53bd89ae10fc22d53bb8c0e19029dcc6b51f6a40629dbc18726514ed636990a8a4bb497428c53b3898a045a9d8c1510f414ebe12f9240a75b0c141785129896644a29d5c3030a324ea63f6878ea74f1974332829a8d930b549b741b98066018c0588151273e1bb437487090d921fbc0dc80eaa74b07c403753a3860e) (ReplayFast.packedGroup 6 0x42aab20c4ff2ab946668cc868aac7f03ec694563d81f203dc671563b8cc6196c14b563999ce160c67f5293a5261a2ab1bc23b05ae09a2b1ac2452385471630b91c4a5ff0b3c97f52318cee48c29d2c03327494cae205932aa487086c921563381ee58ca7c5c4fd1f1557c627795f0ab2f021cacb557d89de55f2a03c6c1280d509e30e9426a3f718648fd52ef8c2a4bba8dec4df237933162748cc4ab1b13bcac65275804a49d29a2c05326894da612582bea69f19ac9a7506f80a641ba834c05120d146760a9919ca2b307fc8ac440180a24da21ffc4010d5a0ffab19c1512bc11d063a086e300b2001c0e050f981f64cac1ce8ff7106e005400290f8ac63019465b54998cd65262b17c513245a1ae2b16c66b101558ae26c877aac53012480080e4ac4f01241b9562584860962b11c1a10ac1472e8e5868aab1316fcac4562182de138428a561f89fe407ab0ec07b2865586e2fe8fcd0b69586616c933aac2f104c2598cd0ac2b56ecae456138cba197c06456118a820d742b8549189ae5242b07c6630cb60a522d2c5a50ccd58360bf919a92770b6449d54d9a9b213742718c04ac171a142d8525581f24952adac36f2b69582605e814aac0f12048be5605804e0434a695603889e0cea817c687205d58068598300aba306ccae855ff826653d2afed5c5029936e611e924c998b14249134cb99b7233646628cb8a877040c15852cb86ba11242394f158d0650ea789cf1318de137c6214f1389ba138c6294ed39e264b2c7694d8ba54e3c546c581f11da957ee08680d702952b0e16d82d9158557e6add92f8abef2bb426e8af0abeb13f491355f389ba137c5ed55f181ae043c0a5558d821e563297cc44d25f157be01f8060abdb3c9c6cd81f11dbd57ae13d82c0ab2b090caca55e9859a4ceaaf3c6eb227b00dc89e55e5847e0962af1c32b004d578605880ec9f17104c7c555df866e0f5a8efc4d523bd5466aeb8823ab925462258c771104612c415755dd8cd24ae2aedc2c705b20bf2aecc2c70e91575e11e92f8abab0b243a44f3f879e0ff279dccf71e760e6479f536ba6d63362ae9c451019157467ea95c32ba12d5634295bb0ccd2d165a28b54aba3035c12c55cf85b22cd2adcc3292b85435eadc90d714814d367c9934d1f3157361cd83a719fd572e23a847d1fd95726343943aab8f15cc33185410a86096cae2c0d7004d570e1208243004d56d61ae95b4ab77091cadd55c184ea199aadfc4852b7b11e43335593889a564aaddc249004d56e616d82e114a93ede3388fb6a77319c49dc537780a64ddaadbc64f08b556d607095acab67137cad94b55972a0b845aa55b388461462ad8c10f099d56be16c82c70d7242ec15855ada5d2096c1208026ab570b5c1639428ab53038412e55a78d0e11441248666ab4b13f491b527b84ba096c11e82a4990b06bc1094c818d7649ec64084ff1909568e04392bcab4319941494fa385b23e8a37bc0550ded5676024959d06e5050e0a186aeab3f2e241708b4a968b0b6c16c8b44ab3b08f4868559b89ea4862accc0bb017a199aacbc4fb2329565608e8144a7db4fb4543559389de1322ac8c2d92841562e212958aab1f01ec0a4558d88aa132aac5c60924415626304868cab030784ac09589022245741615589ab1214fc30b81e10c02021c27d942725ca0f4410881a9014e009c0868148ab1314fc30b81e10c020f5c19581af0aed561e30b958589ea46caac1c07b046e083aac0c1e1035e08fc8df8257060a4f4aabfc2f71f71392634185ac9c8b3924664839d1c8955f608884ce991f16f4647557b8b921714543557989ae138c5b45573869255ca85ac50923cd10be85a842eaa1354244105577854a095aabac2a306354ce699c86b690930b6c4249420aae70d1c6065571879212eaab7c38d095555b631f9044aad71a0c33393df8a8e4f7aab4d4bf004d559e08882c0aacb0d642395563888a11cc24c956180960dd4aafc0250369557621f91ed905620a43ea8fb323da12da36dc6710db5556e26e8a98aab30444a7a55578de616b2aaac3c90969554e3a88788aaa3113c2a394a8aa9f113c926554d89ba13fc94a9033203d552e85a842a8da7171411786d2a8af515c9de55498b762ac2aa3c1d503ed49ae1528258a2370b3488d926aaa8b0a947f952c386920d1c6024817a586205aa9bc29f2a6d550e33684d7293d550616d82faaa7f2a3c26c8aa4aa7b0374a9dc083278954e60818146a45f48bc35c553781c20962a9ac42724b954ce166948caa631374a4e4c6189ba135463247f189ba135463047158e2a1fc2a97d51b05f554b6050814caa5703840a65501859a3f5aa6ed50129b954a608894ceaa4f032c2315525a1a20dd2a91c349277a515c2b05521884a0f92a8fc4fd26dd547698084629f6f3edc80c551b8daa1e32a21c4d7087e096c2bb80cb2885544e16a951303ed54662278fd4aa2f08bc536551585aa544e0ea91beaa23113c1c4833aaa1f032c3474645845e0b3432251b5845e29ba817c44f0ccd1f5e27f84dd0ce246d43eb884f252a40bc08182d5234d543633482cd25712076117881caa170a7c8165509a02212daa83c0dd0366096aa82c3430846540e80e93bcaa031f5c3e593bca9ff01140a554fd867a4ef2a7dd2e30ae153e6a0a8b66a9ef09dc15f54f585e20b02a79c22f0c85)))) (q (q (ReplayFast.packedGroup 6 0x1f9c36d85d2a31f18d42bf82172f06003c8c75783842e014c958506d902218aa82ac57f20da000c0079054ad2f058c0a8814f1a5634b49e29652a31f18ac8a7d14f03812026bc192430afa0e6c10d840b10120e043d28811231d202631b821b2f0608cc166857d0736102c02a8011070a1e9483d880910221efc83f85d32d2e43f421882df0a06137c7e7578384361d643d5918eaf03123c3598d44aeff02ac69b577d8b060c8c20c8386aef7148c24a529f8b264a7a1d7c3af27b55de603d814caeef095c8169775808e0392640c6b70ce23202bb9c9332ee318444b0576f8c1a24b25a8c2d914b52cfe59f8b5105c22e3a59fc2db05b22cfabb6c48108ee199a561cac3158a0b8456b576b890e123481b4b4f969e0b845c643ef87de45d2bb4c4fb07f95d9e7178cfc9c0f499c7034e0daece38341ef8d42aecf0f8c1ed8d40aecb03ec077524586464912bb1c04b06f15a2e1ed968aa0db0894836541d9fee03b29d5c2cf09c24eaa49ec2cf283924ee49d893caec318444055757aeb25d5abafc6630bea4f72baec1a127a52cf616c82db16795d6e26e84e1130d5d66bac817102da2602bacca7102d6262ababc921122e05bc4815755818a0452ae7c2db2b9d5d4e30881faaea30b3c16389c2ae9f42f452b574d95fa13944cd574b859a0b3c4cd5749873a0e5468c5747803a00941bb574589ca139c61f5743888a52a2ba0c791217954d626f9534ae7f109c28c412b907a1ca4095573d887e033c22e573b8d4e5ce63c895da9bc707b40f58de2ae6f13a435752af8c3a3f4a932c65f0cc616aa7bec60b24c9396675380fb1c59373e07c8df49b9b16dc1cf8f7c9b8f4abc6e34d6d9ada39640938dce9adf049c6b74d619ac23732a0ec4e128395cd62378376a3cb18648f257338cbe095ab98c6190ae15bfe29e96fea73713dc1b4939b23f55cbe273880a9c2f008c22981151c2d5cb64f1942113c15cae27084dd14115ca6b9484db09ae271ab94c9c909ca2ec25ded729177a13844e4572989b613544e554b5a96a138426d8beeae4f534c0ee94d49e7f0d642958f3ea9a7009c08994d2ae4b0d641e79194ae47137c27389caae43008c0f0824d22220b1408983d6a84b186c1b79424ae3f07849e9971d813a084299cc2d92672576ab8dcff32bca011cb82571985a2138440554478c0e511ab8bc6070d193f267e49270ae2b5a8ca35526d8c0e49b2b89c21703811e563668794ae23063cb32570f8cea472a173c22304c60b9c0e2570d8d0a0a6aa35ce4928d60e342f2570b8cf20b84165900eae13185cb83c5450bf95c160f081e3036951ee16382d71f4a0bec0ea947aae070b5cb80c2c71fad5bfeb5185b4adfb489470b56fba426505ab7cc6670b6a40dcb7c512f803a44bab7cc28303955bde16682faadeb00940e556f383423f2ab78c1cb207e090412b56ef8c3606bc9b256ed8c3615cab75c0cb24f55856b0a8026add30f4ca0756e78686138cb72c60d2dc71724a3b56e1889a577a3adcaf528422bda0d1c215031200bc0f482310eb6068ab6fc51102ed435686a90d2adbb13fc9ae56db825200cc0378611273d034e058815101a55b66170823b0559521ea4382c4adaf1cf439b81a2adab18642bc56d3817202f426556d189f211ca804c5b90c4219dc8044e89829e05540a98e88ad9f04a40908d56ad9b3d1c2c08ef4ab431974ad056cb842e1604b4e4e7180ce0194738541188325042813cfa505ae409ab64c345279144fe33684e5101537366e68d3e9b9337246994dd1a27e18b26e6cdd9024637326e4cdc902463742b63d6c52d8d398e09481271cc55b1e55d8ac10b722afa8ccd1990c8d5b16b628ab90b7e2adab62c5bb0b8a2af23afc7330ebd5b0e015806ead8302d407656bf816a0422b5ec61723653e5615d8f949c1738441ce8e0aa12b054484a56bb832a165c0e656b9895a045a944d28903c9435686a8230a0bb086482e56b784461fbab5ac02b00b55ace305860716055ab600d96acad6308ec15756af80ce01946ac40978436025ab56c02306e942de0a890b701d55aae07b8d388f371e6c37856a98c2e566ab53c9ed09fe27aab52c53d0baa15cab51c19503955a86379969f847a0a740238258ad3b39041c0969b8022211e00b8846ad330ef483256978c1618aab4ac41b081e144ab27c6132c9d09b6028805304d95a4e1e98e16ad231394955568f8d065a361c685b4a6874d0c02e568b881210b2b44c4e52d0f033c23156858a8e0e3c2d856838b8a181cb40c66b0d1a19347f7567f81c240b2b3ed413092951f6167947cacf718842df876cacf318549155537847a54dab3bc2d5036e0a4ab3ac44d240159ce1ea84c8ace305841719668a11350848449270acdf0a74816566d8596202a95cc6690596139c95c566b853a45bab34c40d208d599e33484e7059e4ae2b32c04b2bc51ad63f4884d0a2618cc35a5663a9a602fc0135661842e1b1272fc6791cbe407ab2fd01b08b5597609c8116a1cf013c873565b8b3645aab2cd5e503c9595e208832706fd59560f2819d0bf5594e05f93b2861b0c34357565182be03c2b27c53f0bf94f8627593e0ac9b1b8c02d564b8a8a471299ec40f21d138d626f880a9a0738d499e8d02ac933d342c18f46aa5313bca945647879217eaa05c4df2815591630f93b8ac870e647c350ab89ba) (q (ReplayFast.packedGroup 6 0x211e2d38846aba7008c1c897bb2f96008c1c880c31a56057c20695d30772329aae9c02307220e4c0618d2b0e4202bcae980ed0f423fdc001964caba7008c1c8839308a245b412f80c31a561c8407d83ad1a7234bc69e80312ba634cc1318d3b21ce0c1c927806705d60324b18c2bb1a69574e01081cea2db574c6a1916d014a329a8b6d5d3004645b42288391018634ac057847b1a8a057c0788ff72c6203ec3288d2eac6315ec0618d2b0e421d0469985a90b4e03146a48d2d083658c2ae9d7cb004645b41c8857b08a2030c6958721015e057c206909100ca41d46968d33018a16a28b6d5d31fee1b8c1dc8ca7075a0edc8b68d3cacb7596c6a357ad80ba001c0df55d3818634acae9978182be5f2aae9c0c31a5602bc0785321804216ca98cc2492ba545b68d08d46908f5f646a4484584c606fa155c2ab2641030e06181db890634fa061c0c31a924c6469980bf1a5a019439085830832076c697814f1c82211a155c017070d076e05086512f3a504465340c38c5a02fc06080c303b634ec1558d410af646044228d3e855717cc2fb82ab0ccd21160ed8d3b263234cc05f8d2d0e4202bc20888451fff11fc6a2484580a601940ad88450df2097c830916c8e7b09e469c42ab851a4f720edcfff017e34b498c8d3301860304bc0857b03b65eb469a41db8e42062c15590810e7a42140ed57ad8bea52a2bc0c62d1fff352405f8d2d02b24c64699805300ca1c847ff907f20f65e0469f8583108f211c1c34fff818202fc20d84191a8a3ffc69f577f8a8a199a98cd799263116a62d085a90ccd57266a18651014a34bc65380fb073e017a9bfc02103991c86390937f2fbe0924113821f1a9234d42fa95c8a6ff1c8498cc021039516962cf85a48e4334cc10e8d35044634ecbd682bb0046006ca6882251a9200842fa87211a8a1144a1e849101911c86699821d1a6a08946a485f71a82088c69d97ad057634b415382171a6e029c697977f1a86025404880af0a2212cc98c937f0e415eb669982171a6e088c69d821d1a6a00840f2823705dd4f5e9eb827920a234b405784831a7e0e74bd68d412cae1e7c38c916da2da4c62bd6c2792f5a4eb69d68d36af5b086c10a8d490bee34d2863c155218d52c612394b1297d00560ae86e100a25eb469a86dd0d9a003400a87ef044608646998d370146329c947857b0b4e209c69f53d182ba03ecbfb97d700b60e741d38d3f1a8e4f44bb657f782ba01440018009000a00bc0758d310e1e1c2481e87a70af6209c69f85a71a925fd6207822720fd5fae10b8151030e0704829847b1a8a103498b93732fd55fce2568506a0cb15ec2c08d47078a4192bf8c0a31a6d5fbe23d8d3eafdb019cbf5c0692fc234d2bf4c39522a544861c983c5077e351c8908d3cafcb105cbf28d3eafcf3fdc41b57e58836104c6a48d4106624f6a813c2c7204d41561129054afc715142fb85acafc317dc6a057d384365f4abefd7931a755f762cd81ccafb7103487357d98832106cbe58d3eafaf1b743839764a353329c69d82f9043240fc698802f21aa07a469a8fbf1f4234fc2bd85f723523502bead6a300ce34d2be9c635046916ce12f81ca84df08846a482151a6e09bc2d957d1ad4634d2be7c39d00b90c96204832507995f363598d48af9711ec6a257c982ba0144131907520fe424484b8013038d41d6006800f20e95f1e31b90e8af7b5f0c0bc578f82a2054c69582891a7509be03385a71a7e01542cb8d4704de329c05280a10146350c6978d37081618fc10a81e92f1e4112137c5a71a7e165c6a3802f073e017436e874704de491c69b426f8156350c137840b081e34fc2d38d4884df02ac6a1802f0af65ef41378d3eaf7b029c697804f00ce169c6a4822110861fbc69581552f7945c60558d4308161034bde8d3e8b67028c65380a71a5e02ac6a185b31a665f1c8b881ccaf8f028c65380a71a5e16cc69997c91a7e5f1c0e657c9814e34bc0518ca7015643e46a157c78146329c0538d2f0b66066469957c584be0bd417851718816103469f976b1a8916ce07d8151043a45c42d9825f1a724eb469d57c381f643b607a8d2a83af08540f490d521da075abe0c021018a5f0433395c90d06074abe0c0210b3e5e4c0e957bf8d9a5e4c7df8fa11a7e15ec2cb8385073e351abdec48f1a89431e20690c6af770ecc6a157b99a72418c69857b780260702bdac3bb0b360e42bd9c2a7023e0452bd8c15304321fbabd7cd2d054e0452bd6c067043e41fabbfc2172efd5eae69c827d1a6549468689250af5334e413e8d2aaf4f5e9c02a840900d2028c69b96bb2f525e3c83f57a9a0f6595ab5dc215042e086c69a8d332d763522bd3c3951a7a00fc1c98060af4b07a469a57a381421944653979d2f4300bc02e577d831a065c12d41998332065cbb647a5aefa160c3d2905326455e7e31f8430af3b0e740508ca6af3707a4119579984fa34e2bcbc41907095e5681f8d30af2709dc69c537380ce4dcabc8cd35248234b2bc7c15502a23514bc6c47f1a555e2e4048d472f0e3ff465357898b06106483d90970702005c9905787844a0e74a08578582aa463abc1c40b213302946a145d3814234bc0a8848f1a55071616a86350afe085c8a1840f0836350cbc18007014a329c2e9805d038a1b9412f876121320bc2bc1c6350afe085c0e085d38e8a) (ReplayFast.packedGroup 6 0x222483f907b1c823e7c8328d32891f0f1448c80a51a860f141ca95ef1a79073e0518d37039e02943d58d42839f02946a1840f014634dcb5d80a11a5e05dc6958151077634e40e78d33091e019c03480651a6a350469692230af641d4be48d3b04be46b2247d7cb014a350c20781771a5601440518d372d76028469781510dfa1f941dd86370a221b3c1ec848f1a821246bf98ffa891f02946a195ef24cd073e2cd97b52802066419a902f039d05de84c80a11a5e030c0bb815502a6053c6a28d3b1a5a123c2488d3f2f4e3504b4b84c507ae047415c931282ef5fc406181771a7e34e41dd80f500c2122c13a801f1fe905de0bb8d3d007e44e23c0c0a11a5e14447ff417788165aec0508d2f072a0c8c23f8d450a2234e402a80a11a5e030c07a905104be34ec1bf82f90f4641ec399878120fe05dc8d18065023e5eba7cfc40b072a447a3d5cd3f0c6e086c20587ab1a665e2c2c18d311013454499147ab9012351c1e287ab0eba41ec720c40b209a018469e801d072a0c8c0e6857b07011eae31b80a11a5e490c41f82f51a7634e413b91368e430554697470f854e468a362c0fb2f5116ce0e880a71a5e02ac6a185999a72097c13e827704e634ac9e88d3a8b2714fc2bb458d81ea11e424295c0890f029465380ab1a6e351c69c80a90b3234cc10b8d2f018618b42bd85950b1a164c69f83c30d3a179424386c5073234f42b68d31030e07043ce86dd21a603ecbe18d2b04ea56f2243c4871a8a0aacbc645998b2e18b225ed27d1a590ebe19483ae876b185c10943ab82aa4a0a0e2c3ab1a7a00c41da8d470726107405586511a6e017469786350dba1b943d58761038a20fc69d4487882e34fc1da97e4886f0aac6a284171a7e104c6a08d2f194e03ec1d997e50876351c1f68d3d074a2462155c0ab1a5e329c69b82ab1a6610dc69d84bd0a3e097c69782f9194e024c28584871a5a5d94386877f222e34d42fa92f904e634e225ecd3b05f2329c07d8095235240fc6a38d310b2e43547d097a4886f34bc65382ab1a66147c21b8487a6b235042088d3f0b4e5dac0e64437a4b234b421b82a72f260bca155c0fb01260254061882f271a34e412f8d3b05e20bcc17a8309054e0aac92c8d2d086e1434bde862d0e6615ec3a044378126142c25690cd106d0aae06182b9055635042088d3f086e142c243848d097a199c2f386ae886f5834316919323010aae9ac960d2765030e01185991a7e0aac69680c3082e10442058d451a82350c26283d7018f10dc9ac40c3818634ac39080af0b663524bf680c71a8619440528d2f194e03ec9d840c7818e1c3c69740c78b3234fc0638d332f3a16cc6a480a71a6e02846539661196f15ec316470f8b663524bf680c71a66166469f80c31a560144390801b02a243e483f8ca720f63e7a2d9c5991a7e031c6998583018634ac39086fb02a234bc05080a9194e5e1c6a140c7855634b406380c5018634ac39080af004216cc6a485a52fda074c12f909102ba5f0469d45b38b66166469f80c31a5602bc010870f194e0e749bf857b070a1e8c7fb81cb04be4c1cbef470f855634b406385991a7e008c00d8021039607345aa85910def351c05188091a6d16ce0618d2b1a8602a46978151014a329c07d85b31a8a0aac69685991a7e030c6958721015e1e8437b80690732350469e84c51fb516ce0108cb71a6616cc65b8d331c82030c695815f0b3234fc1558d2d018e031439080af0042594438787a72122019c03480111a6a35041c3857b03a617e41458666a24315ec0e64e419a7602bc0618d2b1c82057c39090912fda5f32720ccb71a66097c061859909fa0aac69680c700424e2c0e74cb7818634ac0af85991a7e0144390801b196e329c7208d492fda1bf43d38f9fa2420182720c0c31a56057c2cc8d3f0e42160c37d4cb7818634ac0af85991a7e1c8437d85830b0235246a397ed018634ac390815f1a7202bc3d0909101f6097c1318d2f1a760c1c89b46fb9c825a6c1c342ab8556030c69580650b3234fc39080a3014e02ac6538d2f1a8603ec2058cb68557030c69581032c260aac6a486fb04be3e7c69982631a76008c00d80212ebe5fea37dcd371f3e34cc2cc8d3f018634ac8b6840b2f061944653882f1a5d0aae2cc8d3f08323e7c6998583018634ac0ab806500a21c8437d86fd20a61e9c1554f9f82063e7c06180212632074a7cfc0211f3e4986bc981ca9f3f3e7c6a385972642166469f8d49083245b60618d2b00ca055c057872121213e7e08185991a7e030c69585b722da3e7c2058d430ca2572405580a51a5e1b7469b8ca70e0e41ac07d825f23513e7e0618d2b02ae019402887210df23fdc9908f9ea2db584c93285ab0cc203222ccc0c31a565e040618d2b22da5fe46998d3904c634ec12f93ad018634ac8b68d3904c634ecbeb8ca72ba615ec39080af0b320c1c69780fb283a1d022ccd5d30b3216742d180c31a5645b41318d3b04be008c00d80212f75166693080c31a5645b41318d3b1a92463c6a395d30b32163c8b6825f0046006c01097fba87a0bcabfcd32122d95f5e1dc801b00c1498600d9261194e59361dc8060a4c3574c8b6825f018634ac011801b0042593407d97d91a7234bc6a492610b46167469982631a760c1cbddd43d05d5593604995d30af6030c6958721015e03b47fb87411a66))) (q (ReplayFast.packedGroup 6 0x1b1417a85b30dba1b8c372870d0e661d846978231046a054484981790c161fbc27082d100ca4ab22d9c097194e01642e980030b651c361838d388d8b06640048d2b091e16cc0ab8d2d0ba61b743ce82f104be0bbc82596308ba7002469581511a5e19440af8d45012e329c02f979d2fdd16ce1198d37001234ac04b9377194d123e0048d2b012e329c0338065011634d469693af0e8508ce0cc80091a56025c65380a71a5e05443a18d3904be0c140e7806700ca5e420e7c0091a56029c6978151012e329c02793748333025c653804f001234ac69d815d039e41fc84b8709033234cc131884500264c1a0ccc199012e329c119802f2f2908ce0cc80091a5634ec0ae8097194e013c0e787ef0dba05dc69e80c320865f0c6978651207e16cc6984177812e329c0188097194e030c2cc80590ca205da0e7c199001234ac69d81cf1a66098c44041cfafaa06660048d2b1a76057404b8ca70186097c0e78d330ba6019c034800d1a6a35040ca82331a7a599469881990ca234bc07d848e8333030c0338d35032a01a46a096651a620034001825f001234ac04b841d033202b42d986dd0e0e4c1a2d9c097194e0174bd185b2891f03ac82b90d28467174c006800304be0024695815d012e329c1198d370156029c6a18d2f074603ec946805a8467174c0328d2d00d235040338d35001a097c0048d2b02ba025c65380c30466194469780fb05f203ac85c870d023e1dfc24742338452025c653841d074602b436286cd1a7209cc13f87210dca1b9c3b087c50e1e351c31f979f046a10b4119850d05ea0f640f381831f9a54a42fc95df0ccd1c3e0ca928f2fba1c3a390c0970b32329a362c097194e0e8c36e87bb2342351c9478d390b2e164434282731a92199c87e84c707b2577a2e9c25f001234ac0ae8097194e013c3f7907f0dba1cb438486c50ba6166469e470f9a7e15ec7cf46c5801234ac0ae8097194e013c0618d430ca202ac6978d3720d60be48ce8d2d2f66424a2e9c0091a56057404b8ca7009e1fbc36e80c3083a06640568d3904e609fc0ed8d31005e5e8c87385b39a7e0e9cb2d41db831a49420ccc097194e029c0cc41cf801206dc343823d0535002604b8ca7009e030c00480ab014e350c69781db0d9a16cc0e797c30d8a34e46998279090634ec69f815304460e749fe45b3a2e200221c1c1ff0471073e3908d330706097c0ed879d0012029c69780ab1a86025c653804f039e216482586e11a6a1cf469d815304465fd43f78d4908125f821c1c0c301e9076e0048097194e076c69985b30d0611e481b81cb2f56076e36e81cf8012029c69780ab1a86025c653848308fe34fc6a2840b02aa1bec1118d3927ae34ea004c1db1a6e1c84699821700121b74366879d0ba61c3c0e781c1002e0e0a387c0090dba1b342e98d370e4234cc10b879d0186350c205837f002e06fc12f80f48ba7002436e8d370e4234cc10b8097194e0e746a181cf08fe174c6a24009818603d469b87211a66097c7ff8217012e329c20b86fb02aa34bc328979d2f9e5eb4004917b0e891bee04b8ca7009e1bec0e78d43073a1c3a390c0c32f3203d2387d0f500065f3a2e9c4170d9a025c653804f070a0e1c1ce80110ca21c843f7459980620e8c02e440182a234ba1ddc48308f634ac0af8d4481d3097c06180e921d9073e2c18581090e35220ccc5991a5d05debe18d2e812f0eec0bb8d47014634dc0528d43033234fc1cd840b0af6025c6958781039d025e0bb8d47014634dc0528d43033234fc1cd840b077615ec04b81cfaf3e1efc83d8384812f0eec04b8d49039e34cc2cf80a51a86028c69b857b033234fc0bb8d47014234bc28685111a8a100410a82191a6a34ecb51850b05064be2200c1510736102c02a84010d9a1fbc00883808803054431f839b08161d6411a817108020e120e7c1991a7e05dc6a380a51a860e6c20580a31a6e0eec2bd80a11a5e085c2e981ce8777066469f81771a8e028469783bb1a66160405180a51a6e350c0e7821708160e6c2e9c78126c65a721ddc0a11a5e0744947903d2f1e34d46988067033234fc02a81771a8e028c0528d371a8608540f4840b2ad906661dd85d3033234ca2e9c1771a8e028c69b80a51a8618fc2e98d31014234bc38787c30ec220fc69d87bf212e085c0c382352f8a06fa387c3bb02ee351c0518d37014a350c31f86f707720e421ddc1771a8e025c6a480a31a6e02946a1863f018615ec2d38d33042e0eec3ae8763212e1f140e08185030e34c401e80270def0ca41988d3d1a820e84b4543bb8dee34d404b8d49014634dc0bb8d470b4e34cc2d1857b014a350c31f80a11a5e030c1dd8d2b1a721c3cbf58d308e1f00f40c78027049e45f237bc0971a92028c69b81771a8e169c69982170af602946a1863f2102425c3ae979b1a62174e01e964c833306640e64097a132025c69f81770ded025ebf885d31a665df40508d2f24c234ec0a982f9014a350c20781771a8e18d46a188a1113e025a2e9c5d31a8a106c0bb8d47014234bcbc297f08ba7174c0bb8d47014634dcbec918e891f1c3c08a43bb814234bc061883f1a76414469c41cf842e102c1cd85812f3e1efc83d9097228d05de0e78d4902ee34fc1dd93db003e01820bbc0a31a6e5aec0528d43014234bc0bb8d2b02a2014420583c5091e5aacaf78d3d072a) (q (ReplayFast.packedGroup 6 0x323e6458c8f191934c630a935a991f153c6458c8e9a5f00940f24d2d8a9a0712695c5c51f711bbe01b81230dde0422653c021003606d2648c03d00c131ee16592aa98cf47442ba4a078c2e07841084943884e190249dc6092571211e0d992088e7b037439e484381ba482241fc2d702d65c3a41bd5c304b5206e6e585748f870d249e447b186d64f023d5c6ab080d1e8eb4f966a8f3b06b43c0c0dd04b51dfe11e8257240606b407980268ec705ac98147618c9e13948ee475d88664d5a3a3c4e70c121dea3a1c38d26591d06a9786428e7b06b49044721859e0b1c4e4470f845e5bda386c4e513d5005600a8d991b0207a46c8470188663f9a37dce331bee03e468046f79896183463e46e58a9640ba328c6070b7214d4320881b0ab1174e10e93728b670d741b784712b5912f612180d724150fa6168861107d1123e168861100da139c50344878c3615da21bc61f2c9d100630b85fa877717947244383abaa0b8408191f50db50c3632f865d01c25b4412d82ab867a588a145c6172e12083430f92dc850717242b0426f859a526211ac0d7299d08ce30b81e10c01075e9778359004e15340f181c4839f038ca519208838b0f4c8b241bf847e5c9430e8195004e06660d394aa832b06b4071825a82ef027c80540ef804e3ea41ac96d081d731ec6338c6e81d31aac354870107f9030e30e95a2812f1a1ca014095881a05843f7409381725972045c93b05b60b844a14015802a3c5c0f68edc802b07c40f58ed6801b1aac0a64009a4de49cc9f28c36800f18548cf4005800e097c0458d33001234ac002903f1a6209bcbe84007811634cc0048d2b012e329c0068d2f01f6001406180151a6e02b410d82150432001c6a48d351a7634fc2438195073e017c04986dd0f6234b200ac08b1a6600140048d2b002a34ec04a8d3504de5ee204ac0151a76022c69980091a56025c653800d1a5e03ec0618195012634b483c802f1a62418c0ff9658802b02ac6a1808b1a6600246958097194e003469780fb000a025404882272fee352402c86dd002a4d82049c2bb24fa48fc08e84ef2ef1022e69c80091a56025c653800d1a5e03ec0458d3121a61b7c39b8005044634ec10b8d37060a08e40f3927e811700141118d3b042e34dc182821d070634d2006c005014e34dc10c8d3b042a34d410d8d49042e34cc04a8097194e0034bdf86dc801b029c69b80071a7e001410c8d3b042e34ccbd197b8800f001410c8d3b042a34d410d8d49042e34ccbc98fbe800b001c0458d3f000a06643284005800e025c07580ad001a3504697808b1a7e00246958ca701d234cc00286dd0e0e1e740498439038a10dc6a44093a44615ecbdb8836801b00246958097082a104c00640059a5e03a469980091a56025c65380fb01d602b40498007011634fc02c8177000a34f47ef857b2fce1d02074c0932f2a00246958097194e03ec0758d370126434c36e86e50e8e1d840778d35221e03a469d40ef8dca1d840758d370126001c0458d3f1f423efc2cd8d491a8e18d4be9883f05ea0bc469d40eb800e02ac0df8d428127001c12f80931a6606fc0048d2b012e329c6a18651015634bc4178d368127097c04980091a56025c65380eb1a6206fc3288d2f01f6434c36e870701dd06fe0458d3f03331034be540eb811634fc0c688470399022e0048d2b012e102c20c84171a861944006cd4905563512003c0071a6606640048d2b012e329c00680fb1a7234bc13b9063274500360048d2b0116100404585d30dba1b343a380091a56055c6968199000e34cc00681cf1a6e03ac141828b077634fc0df8d31248e34d40ca83b5247d06fe32880c3031a076c69e91211f3d03ae04585d30dba1d1c0048d2b02ae34b40cc80071a6600340e78d37012e329c06180eb1a6a03a4bdc40eba4fa05ec92040e98312075a045c199000e34cc00680091a56025c653804f2086001401790691a62097c81f400d801234ac04b8ca70186019c03480650116000c0068d351a8234b402c8195057649f436e923f023a1c1c30b84bf01d65de4186913a800f06640048d2b012e329c06180071a62061c11a86dd0dc61d1c3ce8733037e097c69c80e9046634dc0eb8d35091e0bd41838d2f02a2424c421811f00ca12f2247c097194e001c6988187033208d436e879d037e097c0748747046634dc0eb8d3503820024695848f24824d140ab8d2c81d3002469580071a62061c11a86dd0f3a06fc69c8199012e329c02780fb01d234bc3f783070b6508d60038d31030e025c653802f03320024695805900ba03ec1c98d391a5e194405385992f9e0e9c69b8d3d1a7e351c1dd832922d611dc2bd8ff52652493c83a4007801234ac04b8ca7018608d407d8d2f0ca21c3436e85991a7a001c3a290530f4e1bdc03380691a6a5c446a046f7812e329c0048d2b01f634bc32893171a8a11ec69f839d22565f3a003c0091a56025c653823501f634bc328870d0dba166469e804b000e1eec0538d37033234e418381c1037e15ec12f80e9226e1bec6a38d3f0c7e1bdc1d68390800f025c65385991a7a030c0c28007004e5f3c1948d3e8e1b066404b8ca7001234ac11a8d3901f634bc183804f0f3a16cc3f780e902ae412c6968d350d8b0aec17745b380ce01940078d351a5a4ebc0df4235833200246958097194e013c64882331a6e) (ReplayFast.packedGroup 6 0x1c0e2a2976c8df707ac6fb80331c6602c4068c06f0dda1c0c06880a10df50a266fb8e331d5e1c14af2902d04ba0964332865f193e0a246d04c9f82a203dc0588c9f006604a4068872f23121c0c17a86ed0e6201bc03896db02ea079c78b84df2ba63f5a8c4c0b101a21bfc38391892ba91c16382825904865794144918b828a0534277811ca11b579481682ec8e0b0284ae44289abca37dc04e809b01323ca47578d01005a03f4144811f205a462c1798f488513026c7578df70132340407e802d013a3ca4af296131c66465c74080b30242053c068872f0e0a0bd417c86e31e9242341448efcac27026c7578df70132340407e802d013a3ca40a88df7016257948168259231a3a04090872f05ea0be4b114059805a03f402c55c9ab921becb09562385d63d22b09c259048640b407a8e332c26028468056139bee02c412e902d023e00b406887050dc64234aead03f1df9574e058803301a21c0c376806f03d64a2478d55c984b240b4ae0c24301e956f6033821520fd43de66890f72cad568e0f0964ea8f3138c1a494790f8504ae167812aa1b7436ca1055898c1e55d63068a2e8b7b16f429a96c8aadb0f4c003556983be15340cf52ad89fe4ab2ab2d3f706be178aa98c67709fe1ae2a97c66b0c0e59b27dec1d505610abe3b887d5055e195c7de5013a026478a3b7c2d70edd5256a4a882aaa47109c3235519ab76009c2a692faaa0b175c9b2535b85b24c0a36bc5c90dae4d6aa7dc429127953ce0ea9708a97f03cc06454b9975e18345e4549b9382136c5c5502585b6409287fd49b21fd52ae03284b308264e023afc2310ebe05e2a4dc2d905c226ba425c3dd0812212aa4ac7c926d951fe270947ea91f0b5c86e5461975613844e2545b89be139c50f542d8d6641daa0ec62112854ff60b895daa7cf05bcaed53e59bbe58f470f53d78cc643329e8cf491e4e18dc7a653cf8cc60924a7d53cb9522181c54a53b19bea3a9c07b8e2c92c325843038962a75f17e4333421f8446087c77753ad92da25540b7890c84e309c417653ab85b21b6a9d1c47f232e489a8fac10323e94e2e2e285cb173e0b2c4f7537f822a133a9bbc0c502354dd6170901ea6e7182ca7951a38c1a468a9b1c4d72e794d860b890b2a4a7085c9294845844621129adc4dd29294d561cd97489c2f0f3c70b50098c0e4022668c41119a10c961ed8324a6a30e9cbd0534588165fa280bc61d202d0a2614482eaa043080c810532d89ee5592994c02b00b94c8e3419684a39b13ac8e65321826634e28b0c61322c14c6603196ae904708f441153078ce65622980c39527954bc633486a68c8b182c32251b9859a46e20dcc0f703714b763069522a55b1374a8243e789be0f9a951c50d2a614a5626b9294a52f091ca5f407980f250b2199c329066611ca814c04720514a4e0ab96c0a51b07acb6146e5831e02dc023802703ca0adc372905aa517011419583f306e941661129058a48b0e5c9225287a6aa3d6a941d0b10ac149fe26f83492df540168029034a0af415c3f487eb0fea20b4a2d92f0a167576c85991daa4e7144c25a841d07925da2937c16f2755499e26f973ea4cb0bb47a552638a9e1772930c3f522e9496627f962ea49f039c24a49438c12250a921c1c9033d477633691dca48314cc2ac523fa4c61a2a90ec43f254612dc0659538a35b18847dc51a982d6576a8d1c4e3291d46860679292a32718c417d518f85a2182c3bd517b819e03fa8b8c23b252d45b6167877aa2a34c04aed5147888e528c896503b845e16fc31094410c1640ea72cce5919f538e675a8e3901f6341a89dc18703e200d4b6b5139853203d282cc4190b06416289bc15502a64dba7e2c2d100da139c7e281fca25719ac3368c12a24319fcb708666a23f06bc93d51178c225c62887c3d32dfa1154072804900824bba87ec62d0bf5205e40b86408ca3188432846c780ce1b1a87ac0492e6943b629e94a8a1a7078c0cf50cda79e0a5a861ce9d1c4a03ec67350b9ad46426617891bea1270a7c8b750918d321aba2c9c6130cca11242258fd50b2611ac12d50818d2e1aba83cc23d2a3141d63098592a0d7102c216479b806e0d3c3cd8070a0d314cc32692bb0bf940de0e286612d25130e16c91d723b61b6c41a850f2e71122681b814909120bcc15c862d0d06464423a8666891340dc0a4848905d2130c3168685232208f43335065a0761aea82bc4df29710f0e1e1843a891318b417882ef0d0e09148c88667206e052417882ef021a0aec0a682452a9e1a1c244905720c70374013505783924c9c12a8296a0a7102c87c504b82a205d281bc4ef09ea142a7ffc0fb02a2430a210c4210a02526a0bbc17725dd3f6e35f95749f7f165c0e849979e2e266416389969e2f0b3416489c09daf0b441658ae686f719b41bd4e479a2a0f746894d999a9a391a6a4cd491b322a42720c06b03d63b4a6e5c01d0042039262fc021004a317c8f283769b334a2c6a483431505364606e80d727bd3606024914c9a934f9c9454d47af9e102c9a84d45829201040a34d43808e010c0a54d41817a518269fc23d1a7b36e4ab44d3ba3a206bc2434d398172045a69bc1af0b671ab42d9921d04b534d622a84531fa934ceae18666991f135427f9287096d322e64585b90b822a0a645ca850b8e2ada004c0091916323c2e485c31911))))) (q (q (q (ReplayFast.packedGroup 6 0x20a47d9882b0faa13eca63961f0c2a6012a63c4fb298d60168d98b00b0072e645cd91a32c3e2e5c5ce86150d823f4ac00c7d50f921a943518b59166a2d6cbe29213059210fc9b684fb067a2b1c06594c6afdb2e7c5af8c1d05c20b24b0f8b032b0e3092a34d46918391c3638697ed13d145c68958c19186230dc5b28ba5184627d4386860722e15ffe5b197c12ffb181caee57fb970a0bb46be85e52ff30a947a557f7982e2f3457e97f5845e5502bf8cb5909ae2d6abe1c82d105644acbce880b2f86303cb158c00af8b2d645b192bf16ad5acebe296b3185d5fbe5b29303168d5fb627284db181d2e16ae78b85168d42560179094970b573c1708b84a53719ac94d4ff5a2fa3fd2bf5c4e10d191f4e3e984baafd30b54982526f888a55aa31cc63b0c7249babf3c4db09ce300a978c16b1efd24f6270816f0cd20b3c978893d0f2218fc18157e5986e257441f8b62afc326c42708b5caf8f03243d88026af8326c426d8b5a92b75d445cf8c3117a627bc4ad883f16bd27b64f684e709c230124f6c9ed09be279a225c4732e4a112c22481ad034e009aba8d7512f822e12bced79d2f8e301a6d0c09d029936766d08cb199620f741ed8d9c99633d441f18d9e995b32b465883db07c632ba6d0cda11ebe0f7c7a9414b89f2021c0a5810d0e7a48240d380eeafbf42a441587f5047e0c348e381a1283214cc2228666afbb0384af257d98cd64274a228c0909b2307ab8ed71d04195f5e07097d6af675ecc5d257d78cca49aabeacdcb04b55f4e08b8d39194e4822be8cc0d0c1a59cc90d57cd9f1a4712be5c2a52bc95f1e306860718155d2eba589d505a22ba2be2c60f0c0e2c1abe1c4d709c6300abe0c2c705962752bdfc4e509c6279abdec4e509ba27b2bddd23901524d5a8e7c0871056473c3fa92130ca60cf42ad9357034202ac10952bf8b8a1a941a494170c9a193c95f93f8af73486c32792aaaf6f187491553c989c60d2493f864d0c9e4afc9e45417a346505aa63c0872b2e052c1e494c6ac371514b0d470d89ae1c32b3cc4fb2cf147ce082936323e65ac2bdac1d50bf95ece5cf85c517455ebe30e808704215eb65b185c516c95eae5eb85c517b15ea626b9444af4f19d434657a582e24372bd1c0cb20594ade8d192b6825705ac09557a1883a13f4a034f839f123e0c2598e8eaf3b18243068c2eaf37092cbccc1e3057d075e0eb836b25dd5e56020804324115e4ebc882bb2d255e4630a83d3038a5e3e8c885feaa530384a94578d8342032c9045673983255cc618540f9b7259cc013540da81e4cd42f8940caf173e34333578787922052bc2ca872f0708bc51656098e7a5e0aa8dcf7f2a364dca21bc1d5086d40ae8158518866f077427d80872c120cb419b9194ac13581401382bb2c115e0ea0691e903ba36e2929c2bb023141ce8399252ab8b0374ae24e4781561d32656ce4719590d3e191834ea59b06bc30d92ccaf03181c89f568389ca5a0abbec6191f811b2627e86c8aef31834b15576b8d560c7a841c6c121055d9630493f4ae4b5c9412d575f81c2471c33296d0aebb19e4170922eaeab0b54b61574986121abab9fc3991d8d483e275920eae7b08fca7a573988160dfab9ac4ad07ad5c9633284729ee314249794f0d9ef63c342c08f70ae23185c35756fb810e187410953a9a7520c02b6bc1a1241149fe306927ea43b135c90e56c3847e559a963c0e1258e5b42b60c675247d5aeeb8291bea14b42949b656af89b659b2b55cd310cc247aab4fc5350b721562ac7c17b2b1d5a6e3328db92d2f078c16254ff809253fab45c1e123ee0b0c12282f0ac87111c7d842bd8cce0af494453f185920b2c4d55355a6aa3494b218f90a7d7198c32f8665263616c28c1c04b23054fa616482cb13354e769448600a6ab4fc49aa8d1ca1f318641b484f727393e3e1af97309aa318246a84ecb8a8606342b94e5387ba20926e3cf8b1a423e5c7c78ecb21f2394a6aacd551b8d35b67628e8f024238226aacd6d025204846aa4d7d9afa55ec9f58ab89afb2b049f48a8883d307a46be536586ee0dcc30c9364ad0b4584b82565d87c600dc1ca83231f3e1e541a84d6380c601a46b144c18982577ab26ce511a7110262888408807b00f40c6964d207e40f4129965cac9b0634b2681ccacc30b3c4c8564da07e59340c6824f007a59762a29650acb719ac3368c72acb308bc4bd5651a05e5852b26c259047a40fa70fce1f1c860be4715507d80aa106483e4e518cce36e622a8453004d366619b8db89a9b35346cc8d4f07c63942b18c61d0e01588e16d82cf21b9584e5608a3d045e29e2218c40f0c6e10c2aeac2292eb9574ea438fb0a94f137ca5355c9831608740ec54e9875a488aa2dc6170a9a077c2fe4dcf9b9e33ea3a6c1e10e994626a2d8a0109c23142881c11308aa0322422d7b50b3600940e6470b82ba098c3858844a1830194860440988120eac8814fb585725d52794d00b29d247aa78dcfad1f6a517a78bcde3072138ce6a48f569bef139c27189e89bc7152c1ea8602993f0b4456e4705881e5f1a37dcde300090a2617694d129e9034612c8243205a03d4144809b04ba37dc6d08033051238cc05887052bca1bec0f3825904860454740812701a11bee14486fb014e3ca237dd5e524ee36846fb82890e0a579478d86fb024e3a0408a80c504b1) (ReplayFast.packedGroup 6 0x1a3427584e72fc246cc30a8b56938726c4bd68b85168e24fc0b597ee928b35f452184b114ae06244e18944966b4f8461049c38cea038427c868b10561dc43a4810302f6051a4a2ca430962062452b894501c22e144e14ad98d863f4a4e1c67509f21a2c41587712d62040c0a3816328ca2f5c9b7860709fa57749f084af179d25166be8b5f05c242a49b7882b105213f424b87711f6630943a4961f02064f8460e418983122cd44a293e9059627cc4f794672cf61db44f8861f174925160c497b309625d4485488330fda270c1688ad9128a2e8c6008b9d206a05b427f84fd24ce2e6c22291eb172d300627896bc974b5c242a285e5173f5a8c72447398d82427a0c4c4b1166a1a8c5cf8a5705922a1c170823b01c21714b3d90a91f724dbc41588290c3e189427e87f50ee23ecc1868c01174a111c9f091cd2da2040c195833d056a1584941818903b2570c3a580290e712e9657f8ba5183d3006b0f84971602309c5d2d7090a8a5a8c84d4b9f81c213e46178b9f05920b84581844b067a59ec24b8c251f5a3edc91d882b0c3e13f427f87710f6a3074a3a978723992cd635184b116be2cd4bd68c23058e0b2427c8b47158e0384225833d215220ac3fa86170ac20684b0e4b99ad462c2630f946a93cf51347dc861f239d1966bf895dc896344ac258865913ce30646188c3716ca2e94303867905c230043bc87492db2040c0ea8b9913ea1394b85861f0c4230d42a290370c065c24ab98c0d07920fa45844b999832181c33c82e118021de42778b989803215435386b72842138c30f8c352ada30325ccc2e10cf21d24b6c810303aa2e64271903718192e6630395f52115279e6be89e70cb212c48958b99215220ac3b88c1327162d6460b89e92db2181cb3d966d03aa30546fb8545038a30029c5d0a910561dc4338941727161d24b6c810303aa53cc81b8c0aa9e70b847dc861f215220ac303967b2bba44fc4f8956d2f7d304e3b88c1316be27bc3a496d9227e040c0ea90372f394e2e5b1978113612e665cf8b991746270c303917189ca57724f3cd7d13cd174e170823b0ce23c6c7d69465105620a491d81550ee21d9420d96d90ba609a25d0c61f2f512d7627195dc93cf279c258865917424e2ca7984ef215220ac41487711f662d748b88b5896bb42a44148fb310561dc430395dd0ce213bca0b84dd16ba45c61708749203e040cafa4b5d96ba45c45ab538b982630bc5af971705c259ec3058fb9185a577430f84e30a8a34c46034ba193ce12c432c8b8517424e2ca79cc1716c619c485494171056302ca2ec7710e925b64a22c10303aa40da9c5c67121523ee4a26882b105220d430f87710eca1e449c5941716b25fdc60a94f32db14e2e33897a9239e5b64aa09637045e207a8e7cb612ada2d5a5d0cc2f17a642a4b8b8835045e5d024f3c65909622e7c5cc8ba32f662cd433c86070d1a505c26e8b97173a2e848b88b848cb319644f38ba5059627d24f3c6592716196461184b1239e0b2c16489e913e627bc1708679215259eca0b8fb926de20ac4f3861f09fa1dc42769474a39f1a943518b9f17322e8c95f9445215119662588659174a0b2458482c717b213bcb5e84aa8cb335f425896a7059213bc854882b0ee25c5c32c8b59182e2bf411d82e12cf63ee49b7945d18291966854882b0ce20b2416386a50d46505c909833d0cb25f145eb8b0718164abc30e86c1239e30a2be2c2e126de13f47dc861f215220ac33894170ee20b24277967b28eb5aac170823b15f63024b8481d528ea0ad2bd4cbcb2ada2f5232cd7c50cb22b1ab8bd0a910561dc42778c2f16be2c0c11d82e12cf63ee49b78c2d28bb187c27e970928b656340ea940f056a020406e945cad4f2e7c5cc8b350cea1a9435190a9282e51164158b9724264d8e19e8176a2e31b0499f4ba19f72513430f956d1741196604392ee896319642588b65174a27d417082cb22e112c66be93630cb21c3489597a90cea511411d868d21520b8441587712d6251a43038c1709623082a22cb9f2e2e2e8a9b1c65926c64e2ebd9938b059627ca9b1c659184619d4bfd936305c24fa4165936f13d227bcb5394170d823f0c4f353638cb2308c33a868b10561f245cc89c317364d8c4a24c23966a0b2c4d846599afa44acbf69445183230c461b8b65174a308c33c860704760b8421f84d7104219647d9908f0a661adc156861f03aa17f430a97d0a88b5fb4a2244b189624dbabd4cb6316be5fc4bfe5445a256600433a868b30065ea417086750d1620ac3b8912b2d62601460b8c0f247612bca225805847619d4345882b0ee20ab40ea912b0eda48ec30f97c309623084b3d8c1f0aa3151492d44b18d1620ac3e493bd09ae12c42a895dcaf532e645d197a91735600e41587d50f92304c60e84d7087e4db49de95dd2f86032c19e94c72d6560068958b6316be5fc4a2257edaff65fb45b28ba518460b841648b09300660044265803ac3e561c6155801983210fc61886a50d461f243ea921326da0cf4b3980cb298d5fb6bfd90a9105620a44198fb30fda5fb4c01980105c21f5435286a317322e6c90991a3087e0cf45cb84fb0c2a46cc5ce84ff24e5600ebfd90a910523eccbf6882b3002600c53f82c9215220a47d9980515fa587cac38c10b00b42a441582c90f921a943519213087e4db419e80cb1a92)) (q (ReplayFast.packedGroup 6 0x36444e18b478392582a582c1710ce24d848558bc909fa13fc8f38c7c93e715145aa46b58c7208f4b6289f314e60a74b37967f019636443388a9d09ba4be455384ff26da1f2435a49f3924605c49b08b0513e62984baa8aa6966b03640134b0789be137461e4b0589aa19c427f93b90c66401a581c6092a6927ce7db91db0c6a580231ccaaf0c722ae249ec219012918e64c6893d053a18e249ec9f32d8a3fccaf28b030c7329cc31c893c9607011c342824505d2521491e82950172063ca2493df1ca12bfe6dc8d3e95f70b5491749f393e65b1411e8ae98a8a5d0a4f9c9f315d22abc57d966f019628dc54e8a610592182c8574afbae562f245128c71165619c463d91db2cde184441588330196315c3e487ed08ba4db4a6b843d18fa0cf47944ae993e608f4b3587a32cde5b140d38545138527ce557898d14e629840b790b2927b24f453949ef859e44fa074cd7d01d1270e6a094a892bb113cab5465989fe501457f42c381720392074d0a910560b0cb598a830312196433480e9160e257460b89c313e60b4457d861515d1270e11f8671238e068484e8fcb186614ccba1495d8ce2505c60586151f8230a426e87d724264d8c61040e9831242a416196b3150619644ae89ef13862c0caee861522be1114582846f01d2260c1e984db14fd2c16af292090f620c249f191be960720ac3528b0293e30f4407449e985aa41a24e1ca83058642a4415865912ba18547e089ef16065ef44e189e893df062432c895d0c2a3f0416196b315065f7c255495d85865acc541818913de57744ae89f113d9257616196b313de57740c490a9150619644ae898309ce29ea4aed6b3047e20ac3fa895d0c3e179458291c7061a0384a9481a12c1a5f6402185452aad2c1685a97c293df42a441582c315061a9458182c32d662a0c0c497df09561a940c490a910560b0c541865913de2c0e516895b130527be11f96b30bca257430f8621092e27bc2a2976d28d92576338923f1f7208a44ae4afd87aa08ca574c80b227e138460b8ae918512beebce972f18150b0e1618a8695d31b048af499b83c24922161c18903c22a0c303899b215220c436a865915d2592c1458afb0c3e1aaca238fb9246e08a416a84fd0e9a0afc161804304960934a07811695d3062454190a915d22a1257dd64b0c3e511c7dc822905aa1d3404d831c95d320c436a882b0fea188493895d5288d266e4cd818893e35f7ca6c49ef982a4afc60449d58c2e0784ac1499b93ce078430f9039237d257616a87388cb32bf40c4865917a65eac5eb860713aa19a4854882b12ba5d2c57495dd227e5c6426984e709b62f345e88bcb179e073c4cd82d5237e4cfc30a81e31e7e534a4cdd0a910523ecc7dc94211741257658282d5238119666be81890cb22bf44f790a9106a1e444cd89f328fa05ac4ae499ba15220d43c882db26de13f47dc861f105a20ac33486070c422c0c35284d32a8208bc59a89f128e647345a3899b09ce0f4c57d4b47839e5f324f8c9f11336136c57f49f193e2136cb258c1e966b1a94ba689f1227e29f2581cf7d22da266c4f8d64b13e127be61789ef059e35f416d90a91f7220d430f86210f2230b4aa0964b045e2c0a582d0a910523ecc7dc94210c3e592c5ea40d381ee034a57ec189047e55646be8189047e2bf48e381a101c22a0c32c8675160a2cd45eb4b05831208fc57e91c70342038454186590cea2c146108b35a4da0cf4beb96d0960b42a44148fb305b6587c582849718512c160d080e10cea49b419e93a095fb35f40c48a830cb219d457e8bcf179a543cbe54afda15220a47d9945f0c3e2bf46108c1709ae279cb59950d160d2bf64148fb328be187c41a879126f62bf460f964b15fe0b34bfa4afd85b620a47d9937b0c0e517c30f882b0faa1f243fa961f15fa5e9c26b8a7c95fb08fc35282cd13ce2bf45808b05087e13d42a28683166a199c1a4844f15f6185400385fd0792078c8d7817d2b8a54e24f3c23f0e7a279a59ad2c12505279e8fb810d2f9926c636191628cb306245b18b5f2f5a2d1c303865913ce2d1c4d882cf2152577441884d32fc25f0427386d5039e2d5c59a8ac726e6187c31091ce966b2cd430e8fe51f723cfc16a972693cf26c41678b630c0e45c45ac465996be5eb45b181890cb22e145ad860716c219c411f80e1238e57740d084d924da2d5c19e97d7278119665af97ad16c6062432c8b590c0e2d84b618b5d05aa279a5c2c1112e7919660c48b6316be5eb4303865916c319c45a382cd158e2cd4abf923e966b187c310964b16c10abe16582e12c3e13fc08282af109927ae27491b293875ef42708c1092b70b44a4c49458592526249dc3d50bf520fe04384fb029112be1708fb3211e407c27e84af2d6106260c48a88896340943b784fd095f040c9f041899afa270c4a28a57031212c441f82e1127612bc4f990a926de20ac27e87712d62040c0828b34895f181c2574959820a136c95a44af8cea1a2c9b7868d105613f426987712d62040c25793e113d65f9c27086152366306a49dcc2f13de0b84854936f127620ac27e8c07088a1dc48f594692d6120fe4e1894514ae0624258895b107e27ccbf28bd6907f2e1430390a926de577441584fd0ee25ac408184af27c227ac5e7883f12b1270e4a2818909622d7cbd689c316c6181c33889b12ffe) (q (ReplayFast.packedGroup 6 0x1a24074414b81c2052a5cbc65b172d5d063448188a0af172482b51e5a2564792adad5b528d9539e2eb94e68e87175c3a1569f8c0e5a7a895c5412255358e0328d62acb719a4b2d532d88924cb2939c4d524e5410e027904287d3139c1f447618c921d82b97c4dd0d1906fe27681beae5708f4bbb470584361c12411c6611045351e1ce8d469c8308a47204c5f803a317a8b4c15522d15c7e11197c8adbf185cb8f5411844a5042ae8c1552dbd0b9e0ae82e693bf5744a79433f867e14dc2ac490b93be242c0b88a1aae2f3d5c7ae83951ec5455e0249156993f5c5c1658c9eae2f271c164899e97135c5c57682c917115c5e16682c715b92b164d782d115892e3659982cb135d27764ee82cb17195c2e57682d113b15b3eb6789d705a22baab67c2cd059e26727c9cf93170e0b2c4eb4f93859e0b1c4e2470186a61c027c4cf891f260e6469356bd9ede343c1cc8f6aad231a0c33196912b85580633282512c014f36868837980920de20e0d3cd038154960ca9524ad63199c868846b2c4d5a9e16d8f4a85570aac9634355aebe0d548e35691871e16d2b22c44d2ad552be0d08255295e1582b20c4db0d19583e3329601a65a1ec2afacb7509ba2dfa3d8c24116ae1ec4ae155d5845e42f2634c7f118d157364c382d1146147668ec897f05a228a2ad3c17f09ea583405c8148a3c31a948f054c7867a531aabfca0105a22c525c7c6a52c812736abf89cd059e2e3a889d36d242e444c94a5483a906199aabfc2c70596277a35ac6690d6a5a42ab9c1cb0e8551b6070975f2da206cca36555988364e0288ac4f32229555e26d8b7caa6b545c518544b8b6e4fac1c595c2833f07740cf4131a8965d1409852c1a58254d24acc2cb12b154e631c8a50aa6b31042738a0caa5305acb114e5b8d120a9203bc1ad00ee084a6e4c2dd268535be15292cc97d73724b678d6f1cb528265fb84dd17d527f64fe8a0898330b8452e4c1394c216ec5314b07960e304c6264a0998322822a25d7451415440e38c944b13bd2bd653985bb14e9278693a8981059a25ea4d3caf5134e0b344f04af5859e0b4457a424d849a440aa87c97d05a2289a1b2cfb5244a09621aac36506aa570aa86d50d16d6138c5b9550d89be13745b354c3889a5634a6154f384ae097406e95c2a9e3571412d54edab8a570c12c5481a902139427189d6a0471a9481154a7a94e2a3c270898493fb139427189fca9b3095c12c8ca72ee952a612097d49f5f53b47d7455f8ca6157a79fcf3f16ce139c4da4f3f89ca138c4d94e359e7e139471a47438d061d0a951d2a32eb62a6aa4ec98f09ce2a4aa3aca2309ce31529d0c06d274103661b480d8a8db06ac7d454698c3a457aa33d4671402136450b546789ce136c62553678a7a270a6e6cdcd26ce34441d08d1a9eb75734680839f1eb5519627384db16d1512e1688af2a7d319c435b53a1819e00129c5c23f108645e29b1c99105a228ea960c4e509c6280295acb7109b22d9a951c4e509ba262a93ac2d1059e28aa924d0d70d6d484e274937ea3b30b2c164897a8ba70b1c2e951cfa7d60e3cae151b98c3606bc2bc5171816e583a8b6d2a3293a135c58f512b86b65cc287cd59901c942be03f8402a13f010c023814ca137009c8e8902ea0730b341638a28979f0d745e749c386d25cc206cc4f90b6e186487c96d501b2270a81bc4dd29e13f1629e90789e7f2a2c27389869c6b138c4c24c858c363212611c541184518e671a8c2d0c7138d631c8df78b6e4fda6b0cab309ba2a8263ecc7d0d124fb263ec5cb0b862af25e7c53d06de2f3a638c369095530f626d84e7189130d65ab8472938716dcb0885710cc2196c4e14c319ac20e7c1cd8ca9198130be9fb8c2d984e14fcad34bd597aa137426f8a8a97ab2f5454d49a58cc62692614c9190b8624924d2c65b1349309e7ea854120f1308e2a18b56934b0a5c76581cc8e330b3416789a48263138c4ff410ba03220d43c888330fda20ac392882d02e219a427082cf206a146486282fd081a058410c904521d21bd4308806d23721c6463d962b026202cc0854ba18c1a38d24cbc99717420b2c1688ad6983f009400f81b49833139c61e4c15888a1252609c4e318d1302e11e829d2cd65a8414944eb888e13ac603d37f0172133a5ebc4d709c62a325eac4dd09c62a3a5e9c4470ccd2f3e7d48b54974b13f4b224ba3803e49d25abc0e316ad2e861678996973b57140a646b5859e1ad25cbc6610b42125257dc67109aa13fc80349c3a05211ca31cc6890c725b1a35ac0cf0ec118e63448639093a35f231cc6390b8a1a246be8b9b0c72171455986b50d1235f4493838d08ae13744e1899102da08f414e966b2cde5ddc6e586710046329c902877f09fa2bea4e1c6b50d1235f41c689c28d6b1a1c31c85c50d122e5c6be8ab314ee26441c689270d6a2e6e24c8aa08d6b05bc27080cf23b2588427e8671019e50d480c8aab1066113438986b509292e5e34486390b8a35f45598a7709322a8433886390b8a249c0b890ab09fa4d8427f8a6523ce2aaa5b0c24505d2512ca424b5fabca29925aec29d2cfd2d6e5328945147518e63448d7d093a18e25acc6111f892d5e06d8026960b463c51b46b581ce03fa31ccaaf0d125b1c35a86390d1235f41c6849918e22c145fe89c3938659ba582cb0512e5270e11e85b701ba) (ReplayFast.packedGroup 6 0xdc418e81cb2196352468c8f3d1c963c3c76280fb105e248c49482652eed068e68c8eeb1e7a068c79241d7854632940eb89e30955075e65282a303ae1e9612d96010955075e15184ab054643947a186ab25d2038c128926f054617943548ca5053a603c3d281d103ad1e961fe92231b99075e14e82a31e86603c35592e901c609449378d7d0bca0c4c18486a9194a0bd407a81d7244a027c20292232d7a18b43d28d191d8a3cf4787938d1c95075e97491a71a72027c0eb4f8780460dda7a1c2a309563294788c61522bd3296151829d307e096c9048243048212ac2d98189194a0c1c07a80a903963bb62f28d7d1cab610c6928f771c2239548838f10994b0a74151983f241212ac2d9818904b6199417a8f870d560c24239843b0bca35f419e98431a4a32947768f771d9a3d0c708821927e603f486a92ed123516ce2d997de9f0f60fc12d82a3053a48240c4831d1f6a090c82882f51f0e1784004843b308634947768ecd1caa384474a802f1ffd3e1e15184ab1f0e11b414e983f2412062412d831d1f6a090c82882f52b5a011421d85e51afa610c6928ecd1b6e3a54c20914aab5b096c12082432b5a578c3c14f87854612acc1f825b241e0a749048189063a3ed4121905105ea3e1cad68029087617946be98431a4a3b3472a8e111ffe3a52ad6c25b0486414460a95ac9f0f06242f080090876610c6928f871d9a39547088e9500623ffe0908ffeb087610c21184291529610e5598425151d61066928dc31d99305632f838f0a163052c08c015147a5fb4c08583f854612ac07192e9088a4394128829d2ad6178c633843b301e3734694cf8d2ed924367628d1901f6392a3d2c90d1a3a34a467287a519d960f6b358ff305e54b1ebe292c6b07713ec91c83131fc9206e2ba881b0a861504ae24c2b986e30342138c2ab07313e427d8370b06f58f46675835863a4c848d3583394f628b4544898309ce4d4e16895dc921b24341cc935298cf206c0718c66b06339541d18e4aa4ab333c1318cec889319942248b5704b53a4683a85e49d1f392c68c8e091d1e35b492a496da50e0cacbb2495f9d2225b4212895e9c9b5a8c7df964e8b27164c9254e45b062339a666ce451c9a3332c07c0e9151133366668ccaaecb570cc074e91884610a44b14e6199fa0622717cf631eae0f8c6d14db19cc238ba486c3a507323b24748914b1b61241e486890f120e1094bb258319df20e7477e582f930629f45168a7b0cda2d62c16c62d0bf960ae2ca91f0ad0724a448a8903123a249c49182cb2d0560a63168f8d0bf9609e3058c7ab04b0a8c35f831eae670a8cb9992d6b047012487c582180920ddac0fc203058960760238fed0cce40a42a081b4b0136024757581b8ada557ac0cc2f3062d557eaaf8376b02f008c00f80e4b0234764aee548381960944a415725847e39429aac30b2ffd33d6016802b000933ce679839519e937366e693549c9b0e8c1cc8e4ca50f0124025825c9f5f0bcc18c4f5b8cc219747d74f5388de096a7a7d2f7192257bcb924cfd9ea63d3c1d383a119f93d3e68283a31ead35de7ad98109a034a1c7a78d771a015f1623783592f89605697b8c9104b9604e30c915eb02334147b1839d1eb9151e33185470a92603e5ab8258b01b170455f580b884631727a7cf4f072a33f2c04c3a31d51589607a905b2c49601e12b8259008e3fa22d0c5a1052d601602490f500460392c01c6af0ad6177a7a9cf631a020e947a95331a66206bc8abd15704b91c5638a8100b00319b43be87f9068e1564329921aafff0bcc18d57fd8b220732bfdc3492fc95fde21d80d0afeb319426d8a0c8ffb1ff43454c3d987a27fabf8c99f09ce2c2abf7c17d1a895fb6bf684e709b22682bf6c99d09b62c32bf0d7e109ce13644e457e19752136c4e249d7afc22f7426d89d697cf262426b898693b3276426d8be693f7136c26c89faaaf3262c26d8aa48ec31d84346546597be0d245f452b5834215725c6d465136613644db4b79aaf24ad2562cacb09ba2b3a4dcc9b909b62de24d6c9ad171926564ca8ac4afcf044c16257e58fea1f242ac865308c1531e9b693bd0196531a86fc1af0c3a096cbf2866321bd5f960d7825b106e198ca1357d989ca5f62ab9c5d72ae55f8627384d913b531a63318243048215dc1ad836d004d1fc663487f109ae31da144d6050512009abefd2cb2e4a0dbcad6562189c62c3a97fc4df174d47d6b1091f525fd44de89b93b6afb3135c4ed57d789b62fca69bcd37035e254c90592cb06de570abeacd3905895f461ad95c2af9344ac7ea91e4adab186487896d4af8b1ec412c57c38d125512be0d60f04b15efe2718462af7b5e048c142ab855656a2aa3cff3237e0684aa357b3ab86095a578c16d15e15eb629e9742af5705ac4b557a999224bdc93d579d835655dabc3c0a72df55e06963835d13bd5dde48e9775a82e246abafcba7084e2ecabadc35d2b850a260868288aea30b3c3b1574da6ae578c0615183ab5203848c192c6ae971384aee57458ce65cbaae3c429161d2b6e16382cd15b54e6e57582c9170d47ee0528d3b873234125fbc61b0ae6198c5fb4c23859e0b344cf4bf7aa0e571a4d6c2cf058e26b24cac2cf059a26524f1d1fb18464e6a4b5c9e302e2287a4a9d2e91a76121c33181949217242c4b5895317ed1ec633287b081d3)))) (q (q (ReplayFast.packedGroup 6 0x6941278cf6838318449a941a58546381c0eb85b3005a002c04e82a3053a002c18783051c0e075c90485b304b6197c12081cb095641d42b491750a3613a49bb85e30af6198c2a785b704520c1c0f3821107da187c2c7858d19ea35545f58d75030e069411181c08b1f32ac2c6c991130a264c4be86092d810fb6b7f8ffb0bf50c1e12082430cc6197c332920903ca0c1c1d7858d09290c1e33185fc83af381c151825103ae00b4151800b0622381c12881d7061e58a425585e321e21a0c29e86ad0156199c23a853083af5eb42f140c98b1e5db2005c2a300160c1c96883130bcd002e18381d704aa0a8c0059207005b5df4255400b999a0c1c0eb8255049e0a8c14e82f50bde0c7435486ab0d8235f49cb84ab00960d6422b8445001603240d38027015e0fb4a098483090a11fcb31866703124d3449f84031f164084738903f005903562598d20805b4d34385804f1c1600b465480fd1d12035439786ff02421fbc73d82171ccd32a6766839d1d9124fe1f985f9041d1c2e6878cf9198634946718ced19ae36fc029806502425ec439695d087db075c15185ef063a1b041838255272e012c25580c9034e002c127829d07da3ce49ff43ed83ae093c025830706b2069c0138255015e0a8c6be8ccd053a0bd41f685f1034e012c3858f3919691c2e02596ba87db343c6678cc31a4a338c92a963d127e250421490b68193002c2f7831d0d820a8c255844503ae0c1c12a9397009635f4666824f053a329c37981b527c649bcae581931fda0afcbb6848503124d346e28d0f199e330c6778ce319da36fcb1e806720dd002e2f7831d0d820a8c2558445060e075c12a939706b2012c6be86a9199a0f64127829d05ea027c1f6870b03ce069c1078027015e0324a09848508fe598c333800b2d463ce42fa8cb519ea358c6548e9f1d4a3afc6ef8d7b0446398c7ce4ca9809e03f47448e131be6383c6f590a08017343c6938cd719f2330c6908ca902b2104c2598219001503260eb82a30bde0c74360830704aa4e5c02584ab06b20a741278ccd0d52027c1f6870b034e009c10796a303ce11146be80c9107232ccb938f391b8b17c465ac925124e2454494967b122517c62f893e499675aec08c48399a1e333c6618cb319c6495441c470b836a4f8c0c986008bdf0c1c96885ee8be303f407d8dc48acb159469345ef86120c1c15185e79e2212aa2b2ccc30be2338a183c1d7060e06bc0d581b3199a32d4702824f054638542968529236615bc2b28e0d2eda3732183c1d704aa32d424b8371199a3814286824f05460a74747980f1b9a148c294976d2366185c6be8371194e03d486a8dcd060e06842a285ed0bce17bc78b9315022e1c2c6be83711a925a0c07c8e089d1f32d42968e04999b075c70381ab0366093c6664e0583ae32d41278e8f036606ac70a8e0520a14356c188ccea19760345605051892e14fc309921f0c5a47c27ffc927125251344924d53800a58f46a94e0583ae093c74781b30356333670a8e04997732ec6664e8f9c0e075c65a849706e20a7412782a31d1e069c0d68617301e3ce49c78dcd1e875db419a83909e7315146754e8f9c0e075c65a849706e20a7481f824f0546307c787980f1d1e0e446e64f25b0822434b1e83a319853a3e0eb824f053a32d4360831d207e381c1518255194e4144787851f0a4e125c6be82f3054e3a3cbe992f30cde3c94491977712513c961b88d4912193a3e1b88d7d1a923a3a787c6830a8a3baebb685b09cab06ac70ac53d19d536f6ab08c1f1dd533de70381b30356158c67b4cbb9b7a4e4407b8cba9c0f0a8c2f24cb5854632d42554cf78bc633ae78a895d004d32d60eb824f15d2385429f86131c0e45846758313196a33da675c1d7049e2ba470a86131c0e58441c881af054633ac706ca8918fa375a675ce1503ae184c7039161088a093c29f866715d2121414e81d727fe0954151847d08da5d2421d8ceb0876610c72a8c7d073e2ad44c9892902da3b1a67bd31f21f933aec218ceb1a36105c6914cebb08639546708d0d19ee346c67581532731381e0eb824f15d2381615185e29b7f105c2068d1a9b7b03e46de8dbe99830e8c1ce8f38997732ec6604dd99c1a381c7024dd7945a60cc3088a7a9b7f375c1cc8dd89b7b03f407d8dbd073236fa70ac29d03ae093c57482a31c2a196c2a58f0f2a4a3baa787c54b2ac23bae1c88d6c9c2b0a8c0eb824f15d200242f0829d27fe111412a86671c2a185c21d8e4b03125db46b6846d2e92121472a4e4b8c5a471270acae92ac25db46b6c5e1087620ba2f8ccd71a4244a466741d783ae4b442f893f70be2075c15185e31ada096c33282430d061b0430990752366146c29484e9063a414498f982b092935b62f881d7092e58a483a4ca5922228cc518897b144e47648f98a288be3075c96885f08e17385467c8cd71a42343c6678d27043235b22f8c2a30bca35f40eb86c10a1a0a7417a849706e217c412d8243194a0c1c07a870b2d46068e6a481a29adb0144a55470b86e2352468c8eeb1c963c3c7048f6b030e03e43854ca586e20c748288fb51a9234647758e4b1d8a35b484a45f183ae125c1b894a9054617946be86c1053a0944132809b0a5a14a48d985f1031246146e68cc52eda181430b85ef302117c618382510d8260d498a85f1230d20be6e6980e84cb) (q (ReplayFast.packedGroup 6 0xfcc33f92da87e7002c1f8849b07e6159412c82571b9606b479c456581a20fc400583f30c3a15940d68085286516364a4816d138d15be54d84ff1531159633f866307e6126c87c823f2b86097435f83d122b23eba1f9c67f25ae175435f849b03ae53621f8c4ab07e20fca28dc23d29b10ff69f88ed713a50fce25580d100160fcc28d85e324460ff42b28259009a4e522b2c51b2446036cbe4839109ee0d6460f807f23290ff627b8ff304ae01341fe80a9015660621fec61507f9146e1c785470f625d0a1f9c0d100165f0400580d107e6178c06d97c9001603441f9980f1afa036c2f1851b01ea5f1405485e30aca02ac18b82d51ffd15966d88d048a375f146e643f387e6146c2f293eb0a8e5d0a28dd20704a65eb21f9c25713c617949f540d180160344b35966f0f4608f434383f309360a8487c9807052e164481e446d847a43e4c0385a087e712ac06883f1847a4bec3d1966f060b036c7c641d7847e0bcc0eb831881a3034435f800b0cfe4b5c24d830507e20c6417995e5008e43e407285632322329cb2585de87e319fc96b849b04ca08fcaf2804721f203942b180b923ee329a1f7c2f31fb50c3e1ea95c2860b002c06886bf1fe63ebc7f982658d7e075e05397fe8347029c18d417f88de41d2068c4ab0876002c0bf825d2bca068c0d78189308603420dcc38f27d5068e0058259048609740d185e31b7a3f54b0886ad2595068e00582590486579412e843b03464fac1c7804d1faa39820d1c259048609742f2856d1faa483c07a8c1482ff05fc1298241047e036c21d800b16ae068c2f181b90652319c73041b98bc6036c2378c671ad9068e1c793eb08de3a420bfc0db01c6002c12b817f035e069c9378b5708de581c6b6417f8016095c06d80e3088a49bcc0e865b2eda178c0bf8fd50c2658420bfd5611ad903be34193df0b69013694395b880170134968804d00160a8c0778c7103ad03be005804d054605fc25590e507e211148e9983b194e4f8c07781930c2a002c0268fd306264f1408dc3f30c01013600581b9034a002c02683110372068c08d95b50ade45fa0ebd46d095506e6026830f0016068cc1c837101c236820d1c04d001605fc0d1809d2c19068e005804d02fe035c06e82510156501c7c681a282ff002c016811a809b002c02681a502fe013400582a30372093c0d981ab035e15b42b7856719d612ac27c96112e92581493b982c8373013400582a32b6a12aa0bfc04d001605fc0d2c6132b09068e23a847d0ccd05fe005804d28da046e15184aa809b0a74151811b0312002c026983906e25ab424b843b01c205fc30b917f2e920c4c0a6814701024a2ca098f8d0c025a8c776417f853a0a8c08d85e500160134c1c837101c25584a67825b02fe05ec0a6417f8cbe0dc422296ad008a56e41ba9289023a4fac3168de28237002c02683712d5a0384897823f24125584025925124de196c725404d80160a8c14e802d095605fc27a86c1009a14c423d85e5105d013600582a3005a12ac39c804d053a0bca026c2a3001600b425585e5001605fc1518d7d0d8200b414e82f5009a482413281e30345013612a809f2c1900b622290d88017002c15181b9009a11b41f7811b201a00b208dc1b900160c4415181d7001606e402683ef034a0c1418782a3053a146c12782550096329c0da93e32abe49bc0c995cb237e0024adf91cd023637142b2451b8372013415192d107e343943d243ef87e20fba236c3f724c101360dc800b06220a8c026977d302612aa0ebcfc30c3a457c25541b9834a16340eb85750372070690581af0cc65bb20dcc1d70aea16340d2800b060a0c3c11482a3053a4b7c2d981a1049e40fc0d981ab0ade159c70a91752eda56fc269846d200212ac1b9921f271e13a428d83210372070408d93ed1862170a0e0d1bf03aa60bc2e181c1185224a22e1c98f0b86264a0e0c1c10cd2170c51c848f152507065518a3d27422a5a0dccdd7269a3e2c6e381b91222246c49481c1120506e6c208d530be20f746618ced19c606e466745b38b1a06949fb457588de58a20ebc58d034a46e42c681d7049e06cc0d58e151e8615d22c7d17d072115d600581a50b1a075c0d5824f0366385415180ab0b1d075e0d2858d054615d4a7281d70a820e442c7cdcd1c1916360058311009a0dc423686af0b1a0824ab0458d801601341b8846d06221abc30b829d054601341b8846f24120624005849708760c3c89781cb034a0c1411492df03ca16cc2418d7d0b1a163a2d9c04d06e211bc904912f0016079496f829d0546062412d849708760c3c0e596ad034a0c1411493eb0012163c07a858c8b1f241c4af8db71d9a04a4708458d9aa617c4672883903da33ba026c1a500160c14151829d03ae0134127903f0b1a07fc8df81891b9a12048be858e8b1b0a74026903f049e06940eb8c1f0b1a37342c7cf0f0721163614e82a3301d15a697483ed832a3e32026c00b034a075c18782a3053a35f4c078dcd0902120c86a804d07da0e44011801f22fa039411f856887db075c0d2829d0546002cc078dcd009a35f424190d5061e4ba41f692090ad33c9465a43ed84a2038c694404d801602740eb81a5053a0a8cc078dcd071e0fb412d804d2b850fb60eb81a5053a0a8cc078dcd090211dc98d82511e1d0c1e30b938e83af02ac00541a58546) (ReplayFast.packedGroup 6 0x271c4cf8cab2fea139426b8a16933f267c27284db16313336aab89be99870a844fb880a95cb183c5694ae395c6181c3078ae4996b5764a228fa495c72b8c3058bc8928f50d44a34c798b8a505c4e291a1128d1c760a780b502121c74ae4499f933e135c4d04c6189ba2f12611c4e317652ff66308c7909ae31b22f3cb570c2a179a57bc9a902de308a132c16b134503be077826495e72bcc305860f17f92bce57b860715e52d3e30686a6967b2cf45a74bd98a8a538a510c60d0c1e2c3a4abc171205520e641c895702e228825b2ccdb01f2386a4ecc60d0c1e2baa483c90713b22be24f2cf8d17a5276648389d892af255c41c89e493eb2f645b2962313e932ce9c88ec307465cfa656d5db26721e2430f877126e2593a5a0c2cd045e4dcc85e95410c422d02655c60b045e202c85e9728994b0b1c40586a70f121de4a3d4c8d89fa31ce30f96aa98e30d24a2c87c298cf504ca7a481d859a207262bc4e3292d311e04383532c6131166ec8cad01f23532397c72f2901310e07d8e42986311bcc024c2b9c06390c07b8ebe985313f48f34b2da1fe136c88482db05c2526a487c085004d075e0eb8b310c0e2cb23d2c7a5121d17c62f8983719852e566878ebf01fa380a5b1cb9516c53096b5e8c251a120e7c7b34c25874a0e5c6854c238c1e181c5934933894a6012077c0ef0c0e24ca1b7c36f2eb530862a292770c0112be2578828983b307417082db170d307659b82d91691306e1b697d09353181c30789a8982f36e42654c1598924274623470b99b21c2c7544c1186a618541e884332ed12e5616482cd1729303e08884ef08a60f54267444f889e522a5f5c2cd29212d8e57382c715f125d62bf857d1e0d1ec63d8897519192cae6d78f7707c63daa588c54b15b734bc23a49f195b64e6a4ecc2cf13550cee1ea833a93a70cc487e49758c0e183462e496f92de25d463949c7afb2276228dc0230a3525e6acf82d905b62ce24bbc5c5279125d61a1834718b125be1a28347188525867cd8c2a92bf13a4a39495398465c2a4a4c97912ee42244ba493f8c1e5dc2483c2d1059a279241cc16d02d62fea417c60710911ec6304860718b11e964b7816f12ad1ce64b086090c1a25ca397c2db1e7d1c2e1cc8eaa8dff138462245a1847e570c69785a08bdf19ac7f745e786b2170e4f8915e8b67602466c44eb87aa13aa2d0c66308ea570a2b2c4fd2845146e1ea921288eb0f448b244718a96180a1f9c34918e90fbe1a483e886671aac3548099014a0efc20343199a0a3acc07d8e3685430a8430586090c0e2c42150c2a11656184462b42a18c1a183c58a426581de24da12ec6053059075e305860f1919060632f8665215903be305860f12e503461db84948017002c06886c1302a324497b829d2412028405192a481a3034414e800b19224bdc90480a301424a9400582a30d563d3c25540d1b02a002e00580d101de075c841966b2b0a08240c041d781de08f4068800b2cfe59ac0eb81af062a553c2ef82a10955075e06880ef2cde035cb358c2701de1e8c11e868701a2002cb3780d72cd6607437981a38cc256fc14b40ef81a203bc0059083046e060684191ef01560274a03960d2b4e11d423e983d04a66072077c0d1001603bc0c09781035e186c7f9825d095648ac0a083ee830303440c080ef0016099418a8023003e113c2ef956b047e05ec1f7418181a2002c0c097dd0955060600580d101de0c540c081d703450c56a7981a7035a53b20ebc00b01a2062407780250046007c0eb80a92e99075e2f2843b095613e407083331aed068e0059818830303bc068800b03460c540c041a3895656a4104917e830312ac27c80e1214e56a2077c0ef01a2002c4ef85411fb25e040c0823f0cce19fc255418181de034400589df004a060413285d503ca18b4b27418181a2002c0779781095503be00581a301de099425540ef81de03442f2817b304903be0c081a3207e068411480d10016075c12c80d701ba06d49f1955f0156064c25586bf0cfe09947f6976d0b6e177c22680ef0c3e05ec7ed82d51a025acc9ee916302060c641f990650c8613fc40c8c0f183a468c60143f396c6305caa68c208633306c6088c2525ba3012132c67f25ad075e0c08243047e094c12081b5008603440bd918a8347034400591828303002c0688ff32b52099425540d181a21b0400581812cde1e8c0d1831f0d0e08f424b972b300e1144bbd846d2199068e0c080d10016125c343823d0f4659bcb3590f9300e0a5c81e853d046e146a0c0c0d10d82002c24f81d703023f0c0d785e51afa125c18c418181a21b0400581a303020c7a0d1c3f3001657940d143f383ae03440058253008e125ca6c977d1caa127c2f1962922c10fc62f28d7d06330dc471941d783ae002c12e80d10d820c649a4933108e2254a18cc0d10016095c32f86c104ba075c7e18663093e17946be8497304638ca0ebc00b04ae090432f866504ba3fcc06886c1093e075c18c831f05aa0d940f2905b01363314bbd804d092e41d42f28d7d002a32920ebc00b1fe6068e06886c126aa002c06886c10345034600583f10cfe126c96b80d12cde1e8c11e8dcb21f2601cbfe829681a3002c1f8867f25ae126c1f9933101a24a1cc0d915681a3002c1f886bf07e63f6406886190cfe4b5c997856303ae199a1f9c00b07e2))) (q (ReplayFast.packedGroup 6 0x34a62148afa96eb0b84b0f475f84320be43af49e383be0f5c88845739a522e3225ec3d321f9067e197859317ee342c243819f077a002a0cfc32f0b261a244f1819f0ae50cde947971c833f08f4a83916f1a16121c25e8bf72b6a067c2eb86851a7e45e419b97ae833f121c2f19087033e4b8a2b9c32f13c608f42c995071a16121c3448bf72b6a15cc5ba85d70d0a45e2667c2d504ee3eea5bac32f0b26278c8b78d0b090e5a645fb4573847a541c68584bd09f6021cb7d85732f0e05240558d3f27b2030a4f1c5930d120cbc685957717ee12f42438f0f25c6178c6eb8e4d2f8656d46fb90a910561f2432f833d13c6032c06e95b91f763074bdf897893c71a2488f4593a0ea14fc2c9800b065e1d8e1de96ec8b2714fc344832f24f6186cb7685930bae1d8c6df8d2e8ec749ec5ba96290d0a3eaa2c9c32f2dda1a241de85e2865f0cbc83a445f945e2a4c6678a6a865f0cbc2c9868908be342c904823f27ee175c00595770d0a4344ae281c921a5117e2c9832f2412035c7f98d0b047e1a2422f908727ee434c711445f8b260cbc685920901ae08fcbe1800b25c64fdc72690d2865f41d419e859313c608f412d832f0d0a541c06b978b087a032cb3595b51bee117c5c4876293c741d419789e3001638463099504865f0cbc83a4d0b8cc615042a194f0865f0cbc1af833d0b26384411e825b019656d46fb90a910561f2424e8d0a865f38442c9823d04b6035c34485e323ca164cada8e11047a096cb13832f205d38464f1859300160d5c3388df70d1620ac3e483672b86096c065835f067a56d430995851a172f542318a9f1c26296a4f1c5930d120a94685476388be29b45188b511542545c9da459393c6384434285930ec63e74904476393c659ac7088593047a37dc83a924b067a10f4854882b106a1f243c8876308b613944bf89811322596485e5087a51e53da708d0a120ea0d9c2c989e3047a38447f99087241138462c986890a7e15cc70850a7a27e2602850c68920a1421e7ce82c32bd51d8e5368b510ec5164e83a89e3210e08f42c950878d120d8c828c5e327ed33de67b97e093c7278cbe1907500160ef49fb49e38aea278c005900d86be41d24f1c57520ea0cf429f899713c637dc854882b10521dc43e48fb30ce2435c924861f24b634c40ea90512db20ac4806897ca0a3296c9de8a5ca01b041452445758aea41448ec900d0016126471a5051a0a238d424b94a6a0cb19c4854868d10564194a4c95748aeb15d48418e119c6a476470850838932002a2bac575132e38d4708d3f70b6e3814aee4575a0ea38441b1857504b541be170900ea0cb28dc3088a90a0a3265c806c2a123ad3ffeb9194609fdf035c11e81a72b8a49446cc95969fb328d426e8a309f5f10d42034fab8c3214f4c1185769f3b14fcc1190749e2f3f5483a45738c323c5c2b94f9b8132028c1074379a1a20de27c5d0872b913d9e2d281cc9e9f1514a354f4393262a5c0368a3c9e7f249c213891a9e770b3ca3f4f25854a536278bd4310bc53c4611f97d305891d8e4c38953123a1d8c5364dd7a89e375c1ad96d4846b13bc08782349e1f0904bce4eed834e06b41278e5092ef299452d8a6114be25dc52c4b0b89be13745854ed795364afc5474b7f9dae2dfa635cc6b282e313a76bcb73282e2daa626cc830c123132706ce0d2a7d3b36251800a9d1f28ec1648e8e9c2728c45458e131541304e7668a72947f304c51f8a610cea39ea3b7c2c70edd3b365358a71279229b273dca5b14be49fc52c4e15854a4b1a512ce151cf62ae250fca4f1496293433986072e5d0de61bc976304b526ee5e489f70d1a31ec50f8a01141a4f2451249b5a152577441582cb136a26cc8d189ba978f2f1c4e89005129d1b6633a823b0db13b0e62d860d19112f265e38baf17924f245dc4e9f931a262c4c393c913093a6e8c48a6514a2264455c82cb1c2a3eaa747cabd15665d145504e89858e0b3c4bf4e7b8c124f2a738c4292055399e2eb96ee943f2f1c1658a1e96ef182c3038a3696eb0a9499849b596ea26d4a978b769cc71834620458d974e2ee45d9858d24cd398621a83fe9cab559483a4e4b948e505c5224e338c1a181c5b74e23a5c6178a70dc19504ae069cbb24e158c1a4f2a709c2c9260d38461b790749c0b381451d86111529383e9fb907506c6178a672ce9b1c4603ec6724e0d89aa137c5464e0b961a505c58c4be797ce136c2728a989c132abc5478a9b2a92505a703caf3296a1a32598c5b722c12c5e6db8b170c122cc2702c60b0c1228ba637cc6f0692314a6f5c6832ade530a6f1c5c7300133ce7d99590903b182c40e4cc19e7633046794de183c25f526efd313080937667ae8f5723f65c5a6ebc6190cc6570c1b6857692df25bcb3943f387e631726e3c33b004d37160b882c72055370e6e193409b7f077cb8e49e5a5d2038c4f24dbd8bfa17fc2a583d69b6f18443058c5c9b635a4479c4da18bf20ffa6bdc3d106a654426b6c23f1aab48248fb8139140d354e0b587389907320c3068c509a9b00bcbe74d2f86ba2d5a694d7e11f4a275a690c6fb1bc1342e29f861313be095c195832d0cbe4e7219dcdb9067533de16c89d695b73e3456d802692773e3449d802689d713ac5ab4cf5a11259dc918426582e20992677c6392bb933b629a8586999f18849b94cab932e) (q (ReplayFast.packedGroup 6 0x2a5239cc27f130a049413f81090c7229ac52c935b02d6246a278c125056a18e471a95dc856b09fc0928109033e181c50082b52dbe0a8215ac639033e279415a84f10e7127963038be289e305ac9ad427f84fe529c8bb427fa31645dc67b918b09b2139c09289892412038c27892e92dbe3fcc11e8109088e279469e827f1c96503c27e897b1302264481d949c99ef13642738125047a04248c88617032a096c974971d03be11242758d3d19ee519ca268a14a32318e4854882b0fea1364273823d0c1a1a244c49191255215642998bd30d0a52728c8c60d068a128cc194fcf9c6a3f3a8c5d18b024945de8bb8124a31738d48bbc60d19dd3a26b6796df1f25049609281090d1245dcaa28e88a2ef04240928981059649d4b6f8a54a2cb12b47fd44af83aa3e8a092c4af024a452e2e28a94824b12bc8a58a450cea0424535868b106a1e444158771130a1a24aee947d024a55143a48a58a29712bc5228675021229ac345819f0c0a0a8441a879110561dc4b6f947b14b112be30684af0b8a16ec08490d3a296434c53b514b89ce2642869d5391322228444f8164895f04243448fcf1c6a139c26c897d1312551433a897f095e1a2a7e7c60d2bb90596334962305b63f5c0b28f0f1f9e086c20d92b0a0e3532c1ca8584837706ec8384c838c0e320a85bcc4f09c227fa7cec349216d3d3e31b8fb8933b5fc427184e513393a7e06597e49d3706bcb5d4e4b8a9a434a60bc4ef182d31ee11e944a97ef15247ce49fb89aa27ea5e3c1af17ed11d62a58474971f1994b2649bb89ae55724dac6092591269699697c692b314f44d24119afa604623e9c4e523411bbe26d87d289870b1c2614247848e4f3a184c14f0ddd0ad630394b8841b0f5c11941098612067c3448b8f001604242db85c5041a35b4b63953914ca0b847db861f17b108360cf85c52cd65b7c74d86170cd227aca9c8a25132229944ac8aaa84030b8491d86d909fa493a084cb8f021228fc184800b2cd65b7c30f84990ce2392c0cf8976821328fc1848617021208041089709010220dcc144201a8b659ac344819f001608340e582291ada0d5430b90a910621b5441587710ce207541008c7b136a0ad4a2391990c4226ec7a790a910621b54a23862110523ecc3388c6b2a4631245ba8b6c93771a24baf8f4f282e2eb215ac671056926d627795f122ee053406e893a841b516c30b83b5041a026404096a3106e3e3401385fb06560cc404f83c728d6177241bc02301ae20da15acaa1282e2a52084c3090c2e5c740cf8309147e3a7ca2d966b039608a4b6f800b03aa1264084426d978213fc5e34109a15220ac3b88c7b10521d9441886d50ce21a244fb89bb288e18943118621229654bc4da82e1047648ec6ea82b504da057c03280b50df2418408484ff1e9e28728a5c67123321a24baf8f4f13ee19c4a0b914a9d3f0c24b6f8a3f0c2e42a44158771001659ac338819f041a075463d8499033e27dc4dd89772a5e3a7a725c76d1c95253e3388bc117722744a1a894ea2b32804b368baea29742a44158671247e18845d6952f13fd31ee3518e330c0e5b64a5c4b8f86122e3c30b961d001612640cf8a91033e27f418496df001619c48ed88291f66452c3048a6118f626328a5c6892d8e16dc338953914ca0b8495d8bd8971f067c5c78a909c1313f46f54b8f86122e3c30b961c971f5b7c0cf8a25171e067c53046c9847e58243649566971f4ae44c64b0789c60d24adb9416861359ac0cf86891c1235f41508e7b0612171454a8671160e2a841aa93631322139c9554b078b8a138c1a492ab23c20b24065920914c90c260cf8e090d1235f473d82a10ce20c241aa84a3294a4aac168898c861319c40cf8e0906121a246be8e7b0542127458392ab23b60b241688a9d155e29844c6823f24122e3c06b918b154d39ee51b85c5147538260058499147e0c248b28bd5033e19c485490651c1220ac41982c922961fb473d8ff3241236448ac8a8b15362a84a0584fd23ce15ba8acc7c917aa45628b2ca3f17aa0c240cf8a9d146e419416482d114c245944c6518b847e210cb225183847e210c088969b2f154596854882b0f923fcc9048d9122b31a0ca41514ba15220ac3388e3520ca256cae694171309382651792b7146106de0db946a960b27f4aee4a3f893a002a2b2c3490ac10c26841819f0d125b1c5828671033e38248a582a117aa42a441886d5105619a48ab9719128a3a7c51f8ff32412032c1848a8b153e50745504309847e42a441591a30fae159454683092acd455e51794171461452e0cf90a910621b5455b8a91283a2ae2582c19f054242a441588310daa2c148ab915923462a548a58a92a2b32a7c8a58aa08acb42a441591a30d1e2a545468a930aca50328abcab71572452ea1197a129952c16854882d1056067c15086690aea38d490495dd019657349b18b052ff644a64c2918f145d2c16582898c927f5dcc49f976e93c714f4a12835d223e278c5e7511f888e2d52884c4e314f9441e36a90d8a19b03cc86650e5aa6a2a8286ccd512a42435630f9646a16f19a4405882b29b61a2a7b8c68709d24e8c7b850ad83920a6a850c66127ad3eae91e9485251e3eaa3b1c763090d3eaea2482909f3b091c9214f7189d23dc2787c6690ce2403a711c4df2441384e1b383572c09375e55984df1529) (ReplayFast.packedGroup 6 0x1a244db899b139206de3b682e10476187c0db82688553090c30a867113125b7427f861f0d7217ec8e283c909d2478c31082a913a1261612192d1131524de854882b0fea0f4c27689c51c2e24d4ae189370cc214cc60390b10ab524de0e284eb03be36e249ac08506c24bba497c00b04864b442c68615215220a47d9882b0faa20b44c289b305a20b2c4fb89350a8a26e42a2800b0ce22b7c11f892f09321a0c58c8667087a1f4a49ac243215216344c292d1001626cc16889f710523ecc51996dd09fe401449a8621126d27de00592d10ce22c7c24c8931286a2c6a4d9d0a913161a9435188291f6620ac3ea87c90fea20b412189892dba13fc30f93d513ee14cc331854d0ab6068412d80cb16ae4db44d991ed193d27de30a89b9893226e24c2c24325a2163435290a910661fb441587f513ee0b444c28a3493ef4b4485488330fda20ac3fa898b130b26f44c2800a93735b7430f89a30bf610fc1e48c9f047e52824d9c43f130d268eb6e90d525cd16362c6800b1366268a4a3c9b909c2251a4d9c4992545268e005858d048642a441594992bba181c4d18941156626cc4eb899b04d9275e85488291f660b84b0f8aaa937f19c45e089d1177213fc9b69295024242aa4d9c6070a9e26a459284ff200a03ba4a0d5dd0c0e25024d1d5dd0c0e090c4d189bf138a2accaee8607215220cc3f6882b0fea29944d982ac938b0784bc849bf848642a441987ed10561fd45c089bd130b26144d949bd889a13aa4d9c3d30cc214cc33196fd1e52096c19e92b49347577430390a91056526451d49858cc2152c2a68f292f260d84a694963aaf21384a5b495392a6135426d89a292a72c7c27089a0855f0abc532494789aa26da4a0cb7d137e2e0427f900512811bfe854882b293257743038ad28b1b4b441214573888e13ae69891eb0c3e5692156d0a910561dc43b696d90c3e075492d42438a9e15cc8a5858d0dfe185c2a78243024a06842b9867112c642a441588290ee23ecc2758fcb0caa41a439781d51f260ab47ff968089d71a8c27546ff80161264335854f0ae613ac854882b0b1a04940d086a30ce23f2c4148fb30e5e1a9484e89ff22b2194c30b89b32cda31e45d344eb8a9e04942c681a7034215cc12189532d0227ec4fb8671128e42a430b91891f9620a49368fb3067a1cbc27586ff1365254e2a78a248b1b153c2b9914b0a9e15cc121858c928f04940d095dd213a42da2c6c985294e28bcac493528ae718342b985c50b761634092868912a606b40d390d315ea251c6be49a783c242624a9c9e121a516362b981250b1a069c0d6868900165b1c4a3c54518f633aa2c6c5730b8a4d8c12194a70c1a475a2b9c58d0ae604940d0860d0ce242a49e3882b10521fd47d985610e5e0d1424c97408ae716341218573024a0684306909d294e5a044cb89a7047e2ba22c6c2430ae6183409281a113ee5a042c686710c1a4f1c345882b10521fd47d9856106921cbc91a458d92a615ce841857289d713ac90745738c1a090c09281a1215220ac3fa8561069220a47d98671278e15cc39790a910661fb44c392b90b191cbe30b823f238607844f44573824a06843068243001642a441587f50ac20d2424c90a9105619a4ae68cc289d328744de8a1516ea273a121c9fd2296251c4fe812503421cbc30b86712152258c121882b105220d47dc87711f661e4430f84e9138a42747e58c3d20d2592c0ea857289d327f43038e3314022f8c6a9947c8487049439781a7035a251c27489fd0c2e1a244b18fb926de187c27e893b04865b4c93549c5824a068433895dd1f963e4c299820c933b0d1c9de4963835a0b5474d8c1c8e5f04940d082a1128e27f4b67968109a619c4854882b0fea1cbc4b189d72fda519c5c682db0da5258e0d08561067a307c3448447228e128ca578ff901d217946ec472fa9022674960872f0da5251e00584a313fa04940d08963213a33dc3388fcb215214cc41586710d8219a430b86af13d6134c10689ff136659b45d48947174d26ce85488291f6614cc34489b3138a0b843b68b9920d127fe4ff966d1759258e67b89fd0c0a181c4f58a010ce2312c6008c41286a258a67bcecd13fa19a4854882d19ee1a94894957e99ef04940d082a11c6a5a024fec60d147e27f42e285bb21a6598453b4af595ea0b3c4c749fd947e33dc092860d034227f409281ad0c1a0684854882b0fea15841a48e352d0248d41788e9a99ef049451f89530c1a06844fed0a910561fd42b08345094603a24a9c60d024a0684854882b0fea15841a489531f9d083611f91f7041a008c08b495d94160b2c5db4739804625722bad5e52e3608fcbea45698496392a069c0d304d511861e481d50c0104960928109033e11842ba823d13fa4bec74485690e7127f6092819f13fa15d431c81090e725b7c4e695dc8e7318e488195dc8aeb0494084819f0d121ce4aa2857519ee3a2624b94a48e7304240cf8689024a27f439c8cf78212067c09296df139a475a39cc575047e3c92230c19f144909fe42a945e824b049413f81091d1104960928461047a096c07192e909e31114343978a88c309fc092863902121184b6f92b712a5118695b923488bf525485442b58692118213fc4f10e725b7c15a812504fe18e408490a92bba20c436a898509b62a3490480e325d208f42238d3d08be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b61e883530a9654420f7c00b01ae03744a38f8d1af60c520dbc313247101e6968800b0932185485488291f6620ac3fa816509f6002c0db860f03de01f421a807908063ebcafd83d1067a578c15786cb0ab107be0db81ef0a8a09b42a28615215220a47d9882b02ca002c38f8945059213741568a4a8e3f1a2452f838d0d06586c30f92372dba13f46f58a5c84db291c52d82c9055907be0db860f04da253c854882b0a9e07bc4a282c909ba2ac4b3d8a1e83df183c3388a6314be4274310972f03de48fa136c60f129e291c52d967b153d06de13681b68d97078c4f4426d946228d40b287d7125e28ca0dbc6150d1242a441987ed10521d947d9882b0faa1f242a7816500160bd408f8985135a151413686cb036e2b3c1c686832c36187c91b96dd09fa37ac56641b78a8a19c434481b68d9719c457084dd2e5e51dc365833d0e3e444c56f89af889a3ca24d6c9ad0d42181c5ad49ad929e28e4513967b1451261658d8acb15ba48ec17084ff04862c624a7ce8f14c9253695f8f9c92970e8c9fa438b8716274a4a3c61d09f645d412a96fa92831aa418e492f89f60f4cb748111221509b62a786a315c60ab413648cd93aa2eaa464c1a105aa41a42ad47d398a2468c636475b8ce217ec27f8e0a8dff044427791e91a8a5a6a2fdcb1b282e2c3a157c2af2c0916367e492fc8a0b0b5484443bb820a4a52136c60715c9090e7dc8c8d26dd0596121854f04da0eec2e285bb2a7229dc44f88a113220b3c2828aab09b605943078e7b0ba6269c5324505859e1a242a796c70a8a1714a9c957b093213a413f8aa1109a299427289c5293239ea1ddc68904da090c2a7875b0776269c4a686890a8a252c0e243bb84da1d6c2a2868904861854854882b10521f547d987d307761b0c28286af28d2134c4a085fb130a48d44ee858d05962e2c21f89a28bf742a441587d50f9257741568607137e2aca282c3bb0fa609b43ad85450486153c4cb8947055a2ef457195dc877742a44148fb304da1d6c2a286890a9e1bfc1dd89ad119209b41dd89ad17261a9435186ff0fa61d6c2a286890486153c28285fb1f71141628682e1171623344678505092e25e2282d0a910561f543e483d9133a10fc282861f0d66555400343bb8dfe42a44148fb304da1d6c2a282430d12153c1dd82ad14aa23262fd945e87771bfc3e990a9106a1e44415826d0d120bb43ad854504860f642a789af125e4c0c17d8fb926de0554114861f2e125a8c1dd839308660a949e88f491192232c38246ff8fa642a441a8791105609b43ad8545048619ac2a789970dfe0ab457195dd092e32aa37fc26d132e1f4c854882b0ce21bfc4d7892f199a1b4c51347d38eb615144de82428eb709b43ad89a70eb609b41218689129e1b0c7f284d328d2405c338868b10523ecc41587d50f9225043e989852f4e181c55989d7137d1f4e4a782430eb609b434486c3202e3f9426989410ce21a2c4148fb3136e1f4a4a0c26d135a25024a7c26d0eb61a2412189b3047e27144a749b384da19c434588291f6626e44d98b93136e0b3c163937b139d26de5c990d72e5a50841658b90936726e4121826d0eb626cc34482ed0a9e17744db87d384da19c412190d70fa63ee453b86070c425f5c34649b9848609b43ad89b30d120bb4338868b1056153c2ee89af2ff224be13689ad21fe0b6449749af8cd62d345a98b33135e181cb5749b39f86185425e8661132b14848f5475b84da2784121826d0d121d6c361910109a61bfc99f86710a9e381caee82db15ee5c3a37fc26d132a1bfa4a3c9470dfd1d6e344826d0a9e26cc4a6875b0d1209b42a785dd05da26dc13689970eb626cc338868b106a1e444148fb310621b5437f8ccd165a2d04a108ad0936f0a94b53475b93661a2413686710a9e17741218af31482253411c868b10523ecc4cb82ed0d1a2cb43ad87d31e6e136c8da8bf4936748541214985935a0b3c163872105b6587c4e5494f9bc249aa4a6cf1112970a94b8d49379ede160c785427f996a34c43bc861f04fd1f4e33a868b10523ecc4e087d32e5924be5a18b3b0c0e19c4b20475b95ae1d6c3e9c5450559163687f89db2c3e26ba274d45f191a5052157c1e329a909b6121854f04da171400592d10ce254e44c88ab309c24064415895b1cf613a44cd82af155513a630a84ed07a610d485742a983c65f52136d0a910523ecc41587c90fea090c2c686a3001624bc49b82a9059613a413685330cc6152c2a685450ab6068412d80cb16ae37844a78a5d2dba4db4310895c84db13a42c682a90596090c35192d1001624bc49b90a910523ecc344854f129a266c13689b313360b2c35186890bf6002c85488330e2620c436a8671246e190427e851109321a0c5d887d30302039c8bd894a8fa7199c21e87d312952536274858d05520b2c12186a325a2002c4978937215220a47d9899b04da2974b6e84ff0c4240144a644e98b1a0aa4165824309d224ba282d0a910621b547dc92370c820b8c0b085050a4913a6968899b14bd0aa6121858d0d46002c4978937215220a47d9882b0f921fd44c282a90a66198c2a5854d0a8a156c4c481a12dba096c0658b5726da28343108a0a85532614121858d0d464b44005892f126e42a44148fb310561f542a782a909d21a244d9d6dd0bf7187cb8a970889d342a441487650ce2) (ReplayFast.packedGroup 6 0xb747548371300a4abc24642dd94fa166c53f84dd150622246a48031202e28b430782cd22364974962816105ba5f6a249c5d509251236534848d150d124e5428a870c4218b475a41c79502071c543448d847228b41178ea2801316dc31c80091bee4ffc8b08e9d1fba1604755437d801629a20e3ca7b0876109c7574017a7ee153c7598eb506fa3aac20c857d0ba218e40e38cd9002e0e7c751821b0c6a18ac24685cc86fb45848f893f72c9e063c025853f06fa4584b278eb50a7e153c7598b9f09250eb61d6916089273e847ee8fdf1d3a0e4c75782250afe18cc207862b0b9e1236403880e802f45848f8832b27ee593c0c78eb5009614fc7599279002e3aac1be903f1d3a1f9c7ee8fdf287a0e4c757848d0926103c7588e1902be41523f3c53f1c910df61959614802f3ad49fb8eb306fa0e7c2e8825f27de40f474e801720b1174620c8eb30ba2336401e8e9d01463a8c8a1880f177a5e222e8c39f207e504474e41c78c3e0df49f78eb30afa153c31c8bbd014a3abc31985cd100a1b349228ea9077e30ca00bc54f044a3acc31c825f0afa005c0e387450fce174466c8bc9177b0e6c5de4bc98b9a18cc5dec0a51d5d17461cf85d097670e548354ba18572495a104c20904712e6e0b58918973313849a74b939d820e7c66e4b919306290ca948a68971b029c0a64b81a2c610ea5a1d2f701322d0c904825b014213bcaca4b7f950e29a486d8a8496eb006c7c34b73a6260f5a5b8c90309ca24725b0ce1f05f203ec67c4b5b8cd619b454e4b43813254b25a0d20b035e198c2434b3b950e29a4a8d8a2c9667377467080f91c392c5658a8423084a2c9a58ad5c716292cb677c84171dfd2c6e31c8fb89627193cb2f4af5a05a011c0d58af520f12c4625085df0d3d2c2e2ea869e960f28dc1178ab887170e2c6e34afd86f62a8a363c927122208bc48b421d8cb642820c5c18b043a1b1a57bc0a704252bd6330854115cb1a1cadd90cd004d150e30d8543035215da571c4ff203a4db256bc4ed2f6d166e90b901b26d90926124859a95a71a0435e869e95a3186429f84bc95972b043058a3c9367113429f89b295930cf48b04a1f867a49ca50ec53f1a612856289922d28812836a7e916086b70d6c1b695ba9417152c57e8de093ff08f4adf49fd93260b2c53349fb9afa179476e49f78cd62e824f4cfab0d0a2d824eecab509ba2a8a4ebc43f191d274e4e98a9b09ae2a924e9c4d52ab52746b7d833d01564d5a4e7d21b0ca64a6a056c07f0159272e5fc84dd17d91bee00286fb03e237b24e0c479228924e6594893902da26aa06fc4f901be53fcb6849bf86c2020c97745fb962218541e9808325de4af405485fa937b181c6f149b989da47d24dbc621253926ce1e9939c935b2c2cb108b1a92c32584643980b186d2616536936d14dd25de53689e1214d253e977902103891e561a98078869f1e541a7494d86a611d41e882031cc1251e0ef80cc8b371144a5f45978c0e138c4a641dd83ba4da205ec685047a5cacc0380bd29120a542cb859b0b225be24a2c08506c258c2496c687047a095cc03903d052d23361a3834517b522b62718be88fa71994b28475b85d2500a38fc6071d851b2630a94bb0d920aba365c61507a20d4cbb446c98c2a0d641e897688bfb3e3469845fb86ee6084a9d456f89f6020ca17453789f6020ca154403803205943448e15080618540b2856f0a6e14bc7e9456f880618542b781648a6f1a2400c82a5080605942a785fb01d21794c0a85371aee33f404190e28bf71274201456f8a563f4a29cc1df2f5d14de30a84fb1fd6101c8cd83d13041116630a807d1fd5100e00c861502ca1a2456c42d387a2009a156c0870c2a13ecbc397af2df648e40a481df015602e495e9311080d0806053874c83df42fc9944079ab2e0f4418a4019947e00642e2800b0a9e2acc8ed882b0fea1f2403c8109144a2a546eb81a1173606de1a4845929ad01e600c91db1056002c0b284990b8a2acc5508d61036e2d6c49787d7155500660b280192b0e002c24c868900f2042400c81ad034e059485488291f6607bc36489e7047e470430f8f3905aa32020f7c0790a9e289400c861700f204240d681a703420594a0c853303de033427e92370c3e17f449d82032be107be03c8109034250643298533213a19c400c8617215220a47d9882b0faa1f240d681a7001605942a78201160e0ab44d18c6b119a07bc5bf42ad97522da40f78c14840301e408481a12832194c299909d0ce2006430b90a910523ecc41587d5035a069c0058201134631ac5b981ef176508065d88b7118c607be1c686831e72199410040cd89de5634a074019947e01e42a7810902ca006427c80e12ac500660b2817b00f204240d0854f02ca0a84854882b0fea15843e494190a7214dc329864d213a07bc583834d003203343e99037128a11745e480cb0fae4cdc62540cd80f2153c150810903425064326865302ca0ab40f74019960e059400582f5023e17ec4968b13159222b44578b0b2e5e0e34341845d019a0064169923b040211343ad42ada15220ac3e48b070a9e2f548ab90651dae251422e897701961f5c99b8a8c83df002c03c81090342153c150909d2152059441987ed15362a8454f8a8b28160e3434184fd298615ba03cc16500f206de005826d09f644040f781b70629)) (q (ReplayFast.packedGroup 6 0x138428c484582c62d840b8816b19ca387c84a8d0e8df71bec6904217842e21141cf839b19c1211676383a719bd122604c8488870b454c1c28f590b063bda40dd23d053a1eacb8d42e985d20a744f447ab8a7e41e4b3542ff8c0e19ac11782cd04de422c91087890a220bfa3ccd3f722c2012c0d591cf1e711bc6b51964e8cbb271488745558cfa2c2a298c1af033d105e16a963487e72c1c53943b98cca19748564381af0a0c0a199c1e122b50c760d881a9004d085e6548ce2838f57e407a403d80160a9201cca7905b2299a014c09900720ccc12f803d209a071c05283b9078a0fcc07b80291afe36ac6d28d4b04fa11fc2418d851b5a369c02982170af2055420b83951112413a014c3f3038e00e4199803d07020ee41e280610052007c052904d04be268c09485310aaa09f43788ee71dc63b941f1831d22791bc60f893a50dda425c2bc8f091e0e4c047824579842e4df22aac03d038e0e041dc83c500c2007c1f980f70a6200a4052904d13462ef44b58e3d1c7e4e941f1831c8a630f14422848307222e444b5857b030d0fce0e38099007a0e041dc83c500c200a400f80a5209a08a44d180051bca37ec70081f107c6450418e8dfd108a0e442bd8b9f09062e4218ec39506390ee67fe81c68703071c1e292f6846307c4882816b04610c76376879920f60c8c7cf83510af6498a0e3c33300720a740e38333007202947bb8639063a41347b489a314f209540b58ee71326155440d8aba863b02640528dab007a08a44d181631c0203dc0948e3f1326003418e847f14f24bd40b88ab4838f00e4199829d134600f4826841d0666071c04c8b2b077242a44148fb3007a15e41c0853114ed0e0604c841d209a0e0401e816302e20fcc7a78ab28af32a54298c63727d10fce279951f0a610ee6114809902c62a5c1c0831d14f205c455a8fc32c25071e31f8639158100f604c80a5209a15e41c983c507720fcc051803d1e6636547968f371e5e3bcc2058581038e3e7c0b695e70f3d0fce2bc83f301463b6a2bcd04d014a026405192f71e6636547968def07c603dc9cf8e290dda120c83d93451e5d0fce05283f301463cca1f9c3b9078a0e4c82680a501320fcc0518d951e5a3cbc01a855507c60c8cb2e83510af616043cc8ef30dda4a3c378914087e7028c79b43818d521eaa199c039134602640b182a50016028c18e86a90d560e0412a80a506663b6c7998d95209a0f1420385791e5a3cdc084855507c63162199c03913460e0412a82a500160ccc1aa80a502c6028c18e86a90132084c82d86ab072641341e283b9080e042451e86f12d460fcc4998daf1b4e36ac6a5821717250fce0f88ee91dce3b947718ed10c7e16041f9965c866700e41c080a502c6268c15280a3063a1aa404c82550426416c360800b072641341e283b90666049449c86f12d4624cc5008f431b29280610b8a011b5e369c6d58d4b1727160420581512d3928060928f4292673b446c281f11de51bc695392b312650e0601c89a3054a058c051831d0d561aa40058099001a029482683c50772101c1c086f1007a096c9f594008de33c146c28ef31e1237a478581290c7e0f8c50043818072268c152800b07720f14052816301460c7404c800d07260e0461586f11b76352c71f8e290c7e04a44c846f181ee05447008dfd1bde102cb65438182c6039ca098d75234e25f44c9897f0476375201cc09902c6366c052904d1e923d1401b83e300724ec46fa939f0dda1bc483d87990f8a0e0464880a32bda2f221c0c393078a0ee47a58f4706462e4a01cc0a51e9202646cd904d1e8a0f8c97b8393078a0ee47a58f470146102c1918f270c7e2ecc3df907b0f320e0401c857b2d9a40f476f4bc989064c047a34bbd9c7603dc6fd4b9f800a37bc6f28187830e44ecb8949a3934612845a1cc9116852e4e7cf83510b722eca5c8cde901ee389a4d1c49f02c63f6cbac496b9bca03dc71049339dce3b547728d7f1dc64a9c980480f92d605b4bd58bf8900f18e4b4048059a864f8a3f3cb93072e0e9466f46bf88b224ba32ac61509791746733800a895f1954257906888b318541e996e90a3a11622e7c7b7220d173693b91108afb068493d45538a7e513c30c90fc891b0d8ca36437d8c3250c216ec2c70ef9071e1f18fe31f3d005e41588290faa3ecc4d1400985ba00242f185e505ba2a2400485b7215220d43c8853d002e290c342800b14d21234aed8a572b0209140f082330cce574c8fb401785ba2a2433880090b6e42a44148fb3001629a4246945f195a187cad18a5680130b745448eb30c72290c6be80170c3e3c6c7db800914d20b5454086c10635002616e8a891d66002431c85451afa184c2b8833d148619d42869019105620a43e48fb306fa29f40e384dd08b64ef421e920114fd002616e8a8900122a121bec2dd1d6635f49b381c685bb127c540837d1306138416e8eb31926246433f849b25ae29f453480cf091a374c6e59817259a43d45418ea90aa63cec5c882d50efd124e24d8a7c86fb127c16e934b0d7e071c24683d903ce48e404392f71ae633640f7c1ef10490b7624982dd0d7a129448c8a7d06fa260c0678dd312663aa40058d491f8612321bec2dd2d520df417a848c85bb2a0424d800b14d20b7406595e5205a0bb4ae78ea685bb1a5c0058a690926324c6e992f719b2) (q (ReplayFast.packedGroup 6 0x3bba076c11f0246399405c93b2802702a474e84850822004c77d817313a5004e20e80ab1de2027c6c180a91d3a029467380c71e06017424288ad1bce10441d984831c4a1b7c39b86dd0e0e00ac19892231ff211dc8c080ed0176004c814910d1d9d05ce0548e9d018e3c0c242841d01563bc404f8d83014a339c02e88ad1bce10441d986e30e661b7402783ab0432085477a8eef138205cc08f81231cca02e493e49c181563bc41168a86915b1b8c39986df0dd61b740278c95025246949cf96db02ea05cc94681f309be08ac77785f720ee0eac77d44119df21b74383805d018e3c0c0528ce7009e02ac77888ad08222cb477d851f08fe389494993591cc922b636e86cd0dc256f47778231acae06762fb8efa80bb0294673804f013e360c015806301523a740558ef1218603f438e8de7016e120c23f8ef9165a3bfc0aa823100ba1b7437086cd2f6256f48a9837f1dea3bbc77b8321138206749874231814a339c0548e9d218603f46f3848308f202dc38e80c71e064b640248d3f0c59031e0528ce7013e360c01580a90462274477f88ad25b2031c02d841988fe430a063c8ad1df210644e88eff01563bc410d80a519ce013c04f8d8300c602a474e86dd018e1fbc0a78e6493a711ec77f49d1846202ac778821b0c3e0294673804f013e360c015806301523a7420d8155263a41ec370815125b2410c05280a9070b120c861415199ce5ad48618483070a3be2063c6df0dd61b741188ef701563bc410d80a519ce013c04f8d830056018c0548e9d018e5ec43f78ef502a2389405f89cb07be3bec26296532092047c94682bb1ddd272e039807103d6047c93e8eee818f106420a8ef91df6031c9864759ab3240a2118c0a91d3a08c4242c15502a23bfc23f8e24846322b477c841901563bc410d80a519ce013c04f8d830056018c0548e9d263a1bd43f786e10dd61d64821805921861c741188de708f212140798ecf1fda094c92849bf86ea43d41ec89ada73e379a456c0ab1de2086c0528ce7013e360c015806301523a7423d84831dfe430c20d815520851fc66738efd1c8a0e8c8b58ef68e3b3a7467390c301fa416c6f346b99d96072a33dc66b0c0e2082200c6790d6e187c20045fd970a09fe992960905aa13f461e40eb97aa4a8c075892f13a503ae4e980eb17aa09fc1e986150d4a0b84619861f2d5617fc27e81d5203e42ecb6c40eb9756274c95180eb17aa308c30a8ad90bf71a0414f823d22de40b402385f5889a5e2a26ec67b05b6188499d40eb97aa137407545cd87a6173226ec4dd289e002a26ec5f501d717ec4e992a301d6079c4978c2309ba1b64b3545f5a546274c07581e7125e17d434483d30b9a39522fdc5f5003257d42fe92a313a603ac0f3892f0bf517f695189d3125e30cc38e45fb8c3e308c26e85fc8beb27745ea9679254513764df85fa84ff297c26e8a5a81d74a8c13f8bd50d723f6460088ad0bea03ac3f8829d22de06843388bfd24da0cf403c45f5a54622b413f8bd51fb2021c30e83d318464bbc06185f5038a43f44e581df00962bfa456cbd51fb24a8c13f84d3115a0f4c061808725de308c2fa81c503be272c02589ad06a6002a4e5c61d2c3917d6331865b0a9a17d492897ae8187021c9778c2307a634c4a2d86630cb6030c92883b4915b09fc9518bd51fb2300435c80eb00321fc238ecc6117691b6656d818f1a591ae67ec8bd504fe2b5c4e9427fa546274413f86b913963c4c61d86d90e3a4c9416a936f09fa582238ec9d104fe272c57088ad0d720b6430b8c3b1e264a8c35290a926de3ee441a84fd0c3e1e44a2d82fb019a08a404081ad04251b664e58c3b095a22b44e88f1304fe1ae4951811f0d4a543433a868b105620a43b8876514122b8416b86d91f4a5764b1b871d2e1d2826088968a9397274413f861d15b24a8a41fd0a926b60b64415883502c61dc43c8883f05f608a40818fbd25c91ae695186b91e26187456c49ad9b7256c401346b9a5461ae44568c01141217144e546b98c724a8c35c8c3b1802100c3f846b997aa18e49518c0108064a8c49795f5204613a45e2884d0ee232d213fc9d1186e4a8c8b689ad125e2b74afb82d90d7213f413f8ac518e62c6a13fd1eb0cc209fa35cc9d1186e19c4951916d135a24bc56e95f705b21ae44268771187a32d45624c3d8c724dba61bcb1d09ba2ca24e8c9d11fb1308e08784552d2527464e98c2325462f544e88b85187a137461b8a5e987b4a8c5ea89d1170a308c52d8c37810e57c430e82ad186606b40d3861f1275308e9518bd513a22eae52384dd1495274604395f10d02424c11e829f034e494418a83cf2b2d15662ad855903422742456d5f3115a2f7a570cae118462eaa570c4dd25fd251e30b8213223a02044a34add95ba13745704c338cf21a9417086b728ba21321b6d47302ee14fc0e281e306da503a615cdb916a90d6e30c8681270e14f41ad844d0ccd2c46340829f1621203e40793ac982b56ec14c40c38156030a603c5db001530060d782ac97d3182c7be95151f8d112e27c80e108952f2639e823f021a57ecc0f8836977b3264b804b9f82da166a5c9c4d524b12e4608997c8965713fca1f90d521e52c2e081876e9403128400549e98ada0dc24d1c2db148525ae3518f1b0c62550249cc4c507ad119e34e8e4e86ef119c1bb493382da) (ReplayFast.packedGroup 6 0x18c0508ce7009e029c778805d00b207ac77785f71e06140c382405980263bf42888e9d0136360c0508ce700ba07ba01fc0131dfa144474e809b1b060284673840d064e004c77e83dd00ba0f341c287ae80233bfc02c8ef90022360c01f8e9d014201141798efa808b0284673802b008a004c77e840d00ba448c02dc0a71de20284673806300aa004c77e840d00ba0f641f185f70be63bdc777832b263e085402d874b210a1d3c37086f5262e0c940ad8e250096399405f81c680b707ac10a805503b2491c0c28ecf2cca0e14ade815b02be399405f8e24807f0114031805500263bf4206805d02aa0544863916920fe1bd43dd805b210a10ac67383d907ba0f8c0518efb1dee3bc401f863f1e020f040b94151808a004c77e840d00ba025467380a31de2085477781510f7e41ec118415180ba004c77e842b07ba067204ac15500263bf4206805d00b61efc3f0842b07b20f741f18efb1dee5fcc98f405b80ae058c02e80131dfa41ec37096b5218603f438e8de7016e1a1c23c9739064240a48b7404580263bf4206805d008a3bec19383dd08564e0c3de40459e06011477880a3014e3a7402a805d00263bf402d862510821efc314805d20f65e5a02dcce71d3a0554781806300263bf4206805d218e45a483f86330dba1eec83d8f012d6a10ac07e83d91bce0544024846f06564322022c06300aa004c77e840d00ba086c31b8431218e1efc3de87bb1d3a1b8437587ef012a4304050832502be3bd47328ce705e638940158efb017e272c1ec83e301ea3bdc14696e11fda5992008c0591df2015477f805d00263bf404e809b1de23a740088efb00d20114781821b0c6e431a022cefb01363a7404e8ef10132339c02a80131dfa3bfc206805d00b63bdc02283d900fa0fec21584090f7a086410a87ad1dea3bbcb0b8f951cc9016e206803107b6448a022cefb01363a740aa809d1de2026467380131dfa01147778215196e1b42022c0451df60274778809919ce01740098efd00b60c94101818f25be4f8c2b68f010c7e2a1c1ab94ec864b339c6a68ece80b7004c77e86dd0d9a32dc875401181363a740aa809d1de201540098efd081a017402d842b2f3e10c41ec8f011e0617dc77782152b7a004483d832480230274778805500220c8c37a8ef7210a01141de8172864b01740098efd013a3bc42188f030132339c65b882680b7026c74e805500263bf4206805d0f7e1eec83d837327f645a202cceff00b6016477d83251b060dce04e8372864b3bfc02d80591df60c9467380a306e73bc410d82151e0617dc777432580263bf420683731de2029c192437380ba0dcc3df83858dc24ca2192c0591df602440098efd081a017419286dd0dce1f7c3e2842b07b21242192c05700ba0e1202cc0131dfa103402e83250f7e1ef437087ad0dd60164778809d014e028c6c18ce7070b0e14b5a405980ba004c77e82190436085477a8f031dde01646c183dd27123b3c0c783af1dee012c9948ce701420eac4d68e9c875f0f2c89e84ad0966047c9298e6487570ca41d8802707223fe42ce959880b33bbc02e80131dfa026404d8ce71d3a0eac780805f26a201648618ecf1bce080c37243ab9e06004c77e83af0b323bda192c05d00263bf421583dd07b6360c77b809d1de2086c192405b80263bf477f840d01da360c04c809d01363bc41b98ce71d3a004c77e805d070a013c3df87bb0dc245a4001805a86e701740098efd08625e7c7818f010b2a18b2076c0131dfa3bfc206805d00c6120c712805102be03b2192d79f1e060ebc78042f399ce00ac0098efd081a01741ee912281db1fbc9c087bb095a10ac1ec83dd05e5031e6f380ed1df501761c980131dfa0dcc02e8f01074e0e846738ef701460264050803f065211ec7788d831d3a0e4424184771dfe18fc28881551c4a014419282190436085477a8f031dde16748c082b716aa031a192c0131dfa103403186cf27020f641ee84ad05e73fec77d40c784320bcc77a405d86e60e4c0098efd00ba0ebc2ca8ef70fe2488c05180991df632c47788d83018e1ba43c9832480bb0dcc1c980131dfa3c0c1d58eff07663bdc8b583290af603242418e2500a2057c02e83c31de202740538d831d3a430c28883df1bce0124b4843df8252417cb1943c39dfe3c0c1e18d83008a5344add82f30d663bd21e1c0131dfa3c0c31b821b1dfe103c031906d262d01760098efd081e028c04c80a11de2360c74e821b00c61cec02e43b387563bfc0098efd081e0e8c67380a3013202847788d831d3a18dc1f180c70a2210ba1d5c47b06e70e4c0098efd1c8a3be41ca95ef1ded05ce19585f706ea3bbc2b692471d9d017601f80c707b20f7477d832b00ba0dcc2378de6818f4e247fe8ece80bb26fc9d2856d1d9d004e04f80a51b06339c02e916700ba031c78180a519ce02a474e809f1b0602ac778841d0dba1b7c37087930dd6004c1c98485115a379c0b98eff07560ecc77b83a51e0216549ed922306423bec1ef841307990ece2378fdf06520ebc02485a30b3a4d9423b875887570e4c673804f0056018c77c92d9165a0e7c23780492f6256f47808ef51dde0eac7679389220a0f6408f8123200249f473243ab93d215b41ec93e303ce01ca0b9cce70056147c23d8ef925b20e7c0248f0107860f649c480731d9e079c0f5856d27c6)))) (q (q (ReplayFast.packedGroup 6 0x486202fd6391a0d0176603973280b7343c6218ebe80b30b6458d405581d6527a027c22f059a0bd40f38ff30472068464b8be8808b0b6c99d403f9222245c7be8926806f1514724403181ca011c7f9402b8bca35f47804013a68a00dc1f1834e80230f8c3cd4001802200fc0008d83013200ac0008d830132339c027809d1de200c477f803f1d3a05540098efd0a220154206801100ba0164777804503ce017c3af86dd0dc61b9c77a87330f8a2e840bc88411cca08b48604059809e055420695bd0dc2017a022c0011b060264673804f013a3bc40188eff007e3a740aa80131dfa144420680110cc6197c332819b03ca0af415b8e651dea019417c905c805708f438e400180623bfc01f8e9d00263bf4288840d00ba018c022842b0f7a1eec3e086eb0e660164ae88071000200ac8b48ce701463bc4115807480b3016c6f3803f1d3a015408f812300b101160098efd07c6011477b405b80263bf40188eff007e3a74288840d00ba00cc09480951dee0114aa58070808b01540098efd07b20f7498f8efa807f00c477f80110136029c6c18ef100da379c01f871b008a079c0f5805b1dde39940ad819b03ca049c0599124808b00fc376809b1b060284673802b00aa004c77e91411ca601cc77b8efb07b24c7a01fc06d1bce026c6c180a119ce00c477f805d20f61b84b5a80f91c4a120c77c803f2cae0112036c05500623bfc00893211cca056c129809b1b06018c0508ce70056029c77880131dfa00c477f840d00ba3b3c99490e703e21b7c10d82150dd63c0c7778e530339015601880110cca004c77e84ad00aa01b473284cb0d5a13b40488d830246049c74e8de7014e3bc4057804700923b3c1098ef703e20f8c51740af802212b402a806d1cca02446c181271bce00c49f0811f0cc6197c87c40918062004433284ad00da1344732805501363a740908de700820c3a036c01100aa047c8c6405580263bf40188eff00ba02bc6c1806300aa3a7405080a719ce3bc4027802b00da00fc77c80910906389405f96bf1cca016c05d806f1dea24f437440bf870a1c6a05dc0a71de20284673801100ba3ed402d8133107603e46f34091806200fc77c8eff02be120c712406d80aa3a7405080af1b0600c477f806d012203b41798ef9008b011477d406d80263bf402e80311dfe10340578d8300aa3a740508ce70a0e0e143f04055815e360c0098efd00623bfc206801100ba058c288815500aa3bd405d8e25012a3bdc28387e10fca1c2439a963302ea379c03690c2812b0f8caa5913c80ab00c477f815500263bf42888163015e360c02a81752ba20be477880a319ce430c24180951df101560188eff02aa004c77e851100c6103402e872d0e6a1f1421586b307ba3c0c77d85f7043e03b43f780551df102be0098efd00623bfc2068011013a026c7788e9d0a22055405780bb1dea0be49c295d08177030414240af80263bf40188eff01363a7428880991c4a430c82587310dc202ba036c3bf25ed016e00886630cbe19940f381eb017500c601880bf00da3bdc04c8d83006e004c77e83e3268a1e7c3d686eb00b500c60368ef700263bf4673847b1df200c41918d4680db004c77e806d081602fe23d8ef881770af477740af99ce017402f406d8022004c77e80af08f611fc77c8e2501764134673806d26563a747fb92931cca3ed415c817b05dd02ee826801119ce106407c8de70176012423780e502f608fc11e82ea815f3bd405f8e9d014e3bc410c80af1b060284673802b00c6017423f8e2502ba439a05fc0bf209a339a05fc01300da3bf2057c0131dfa026404d8ce71d3a01b623d806d1df1016e04c8d8301423a749cf8de700e2031c08f8123095a016669c8e64802300440098efd00b23be405f8d8300b6028c77881511dee0f8c05783c51e0218fc0b98bb2815f004c77e80a31de201740578f030c6e2a1a057c0131dfa102c1f1805d015e142c286842b02e73f849a240af80263bf41f183230816015402e84ad015e399426290f71df502be01b80131dfa0f8c0508e9d01463bc402e812320ce0c243cd8219015e02cc22b8ef51bce122401d80e482a3413402dc0bf1b06004c77e80591df2102c008805d19ce054474e8523014e3bc40b9805b03b207bc77b81c71df6142c25690f683df3a740538ef100263bf420584fd00ba0c8c994802b0dbe1b9c37587970f8a20940388351085a10ac0f98b9883b33bc47678325217e4e220e3c32b077a148c025856d292643d41bb837526b211fcae589a482e702fc6738d8300ba0e141ec8011017e360c0098efd07ba3bec1f18ef7065624e473284c100b23be40a88e9d014e3bc4205805508fa11fc3338e250be6055c98e8f0282a3339c009806d1df9031e9cf807119a2031a05fc0131dfa004402c8ef90132339c04d8e9d00db11fc8298e2480b311ec008c0131dfa3bfc20680110a223a74050809b014e339c6c18ef1007e3be402c805b076e120423b8ff480b701740098efd1e024ca431f90e080b3004401f8ef900263bf477f85111d3a026c6c183dd07c63bec77b870329d100fe0098efd1dfe144474e809b1b060284673802b014e3bc402e803f1df601641ec842707c6016c77b8f03263e086c9a18efd07c63bdc77881f103d601b47678eef0096063c066899080b300fc77d80131dfa144474e809b1b06) (q (ReplayFast.packedGroup 6 0x81e01580890a7e048c0cf81ab008e5c948b086830bc507fe60789de83df58a416196928113081c01580110bca35f40f78255008e06d4b8d92d3224e34b404441ef9afa1794103812325ee004400581ef150e22245348a832d66082433882cd19f253344fd86d30c46089c01782df21cd07be7f9803d04be35f4091802b001608fc153821f03fe249c0f7892483ff08fc7f9803d0056087c8438e4b040e048c8ed882b0fea085455c8abd298216f41a381fe842b002c09191db106a1e4441886d510563fcc01e825f1afa1794103802b25ee004411f82a70c1608540f78a750d0a15145e99599230625da10ac2cd1efe3e9c11793b502c633e416a8b61073a120c7a04207824600ac005823f054e28b45158a3b0b96081c2f282151fe600f412f81ef1472087e2a292f8842b28dc0d08255008e1bcc2c6971b0002207c78e42079476172c85488310daa067c29f8613008e34d40d584eb1c0a28bc6a896670c3e25ec06b893a824728f4005812314f106fe29f802b007a09549fb90750bc6012434297250337078c5fb4123859a002cb09802b00222a2456581bf0bca35f455d8c9b1e5600f40cd8aa3068e3cf409190b53009066e56080db01c603842238d3f1f1a264c32a819b152d06fe5658ac112520b340059613005608fc0df80e1088e264c0b58f7f0f121d4410395452496383a103c0e1034206ac0fe85e71e8506fe56082cd00562a8c33681bf03422fa427280eb216a264a0dfc53f0056032c11f8ff327ee41d401e85e3067a01243428afd21f25ac422c80ea80570044005802b04aa081c2f2819f037e29e45568aa320ea4f4c19e8acb17d628f20dfc02b040e17940df803d047e11a49254207805600f40df868504aa4bdc0658011001608fc2a293f727a6199c6be8207042a360410f8cf91e7a08ac11690a314fd08b61cc976d1e8108ae5508a7d16ee252a10fc3f323b620ac3e48985043e08bc1378aab09ae2a8210fca3326da28c210ac23f238e0aa42244209950e5e0c5344207805609549fb8d7d037e00449e9800b2c26095401e92f7047e002c4948a79040e09f413b82c1108a4c847524207847e1514bb6960a837f00ac12a8011001641446be93d3037e2afc55d8ac114f22ab451e866b0c42207426a84d7156a125c55141bf80560954008803d04be08fc84393d31c9641446be80cb037e19cc345882b0fea032c153800b03de2a1c55c8aab0b7a428c0ffca950bce2a820f7c6730d1620a47d988310daa200c3108b772846532ca10923f081a0fcc29a92a919da41c40298889233a2cea0dfc00b155229d455e8a3921462ddc16695dd153e136c8e3898e805708fc0058ff3008e06fc0f7802b03e70b0ca7a402b9fe600ac0c78047047e5d9439c8ff30056011c2f1846f2d0907be01581ef016e07ca0f7cff30056063c02381ef037e3fcc015818f008e004411f81cd0af61a145d1829516ae494c05e846d21f214f42cf8d7d204245347b28f2b1b4638dc7ab8f5d1bb23a0c10d80630646055c83e41bf8056035c0f981be83df08fc0f741f39fe6309cb8d41f1847e553c0e641efac7659420dfcff30056063c02394ed01ae047c97b823f001657fc63381bf0bca35f40da90211a0a368c18c81e724bd06fe11f91d10c261ce42f1945321f900ae7f98047047e002c16297d5012602e407081bf21323fcc00882a704be309c2f28d7d0de63c747958da320e600aa0dfcff3002206bc97283f0802308fc00580a3047207bcaf28ff30196011c10381ff035e069c16290990bca35f405c80ab1b46009c7b18321037e07c469c811f2cfe0dc47ab8e2f19fa25bc00890a3180507c67f995e5008e069c05c8027047e044450541bfabca08fc16280b91fe6069c023974d006206fcbea41ef801608e4051823f007a02ac053809d03de0afc16282d504f609e494c85e51afa07c40d08255041217c40f993c5138a3ec433385330a8a08547f393c1095508564a4833d215220ac3fa855d12e646b44b841f3801608e411f803d013a07bc94c85e5057e09e40f88255035a069c104827704f607cc013917d2626374423841f3804609341eb91551b7907c60058239013a281a0f7c00b03c208e20a8c2d102a107ae2ea96ee83b30a7c340823d250e45320e3d69f0fea20643f98fb30c0e1884a10865128824decb388642836318842df94cc833b3b24762839919c5066e212834525d905e61b18b3082eb206c00c4173801649ea0aec0f71995056e2a0857682a3139c308877a82532b9c16c8af8824f1514bda4123954603ac4e74121813e0522076c4c71f61031e29f8233035206c4b9083d5004d030e19e8b30817f0b641214017887e005a059c6610ace11ca057c2d523822cfa03acb77144a181c54e80750d42476c41587c90faa024405780b28177565c1e8807904aa14e4ae240af90561f2404386a125de4efc0618ba523d5024621f94c680eb01d405780910ce202cc3039435131902ce3038aa6815f181c54e40758c0e024403a8a9c8123181c49140758d4202448ed882b0f92117432780748123181c0484075a03220ac3e486070d4201d419e84630123033c4c64075887a406441987ed0c0e1a8403a80cf1e52485450d4075a032181c41987ed10561c9435086050d4647acb49900b25de3ca428e810300d604bc50d40718ce61ff42c3406d89e6) (ReplayFast.packedGroup 6 0x5d441818dc9020107c64c884e50a622cc49b1876102ee3812027c04f02e22acc16f80d9809e05c4559816b13220b6c17a867904be127c0b18ac1054a1b6c27e80d9005233ec72c80fd28261a3c6628aaa81b30bb484686ff01961a3c555404f81b22acc0278209154229940f882c7096213fc55540d981b20b7e24b8aa081b3036455582f504be127c56082a52146032cad58b5e841314340278aa103e213f427f8aab280a2644a3e878b105a476c24d8ac083e30b6c33c90250d4a48ba06cc2f504be33148c38509020603643b7849f14ca2b04152895f02ca3fcc1ea8fd51571013e16d86790cda115c450889f156603ac0b8922f09fa13fc555844d009e03644c880cf1e760b3ca3e968720561e243c783e10e4a1fb44dc8a9481b313bc8f3922716162992027c2db0cf248bc28185010f8e1f447d9879128be0c04970821b208900263e1834928ad001e06c84931232013c0038a430cf2002c53489a315062a1c30383090012115c16f8a8101d605c486e922f058e13f427f8a5723ce29fa003c23d01b20a7c00380090342013c5418a870d0233d4542950b01ba035c69e80cb2a6e29f448c800b14d2127c2268a8114fe05c42cd410b847a0a4c14a818d03e2598a003ca87001203648498a43001629a40278a830612181c0038a2d041229ec08586171ada329452b4209800e28b41568008800f002406c9093148619e40058a6913460c24166822f1efa137402284d3150a187c33e8545021629ec9ea925b2202001ca7996a30d325f8a085c0d909c6137c53e84a51501013e0058a6901b2013c8498a8714860be4542810b145a0824179c2cd09b9042e06c8009009e424c33f8a43150e342c24d8a7d001629a41848c010c36121c53d84e30c1232949c58a56809f0364004849b001629a418481b3035e06ac51682cd064253b402785b7021615ac54382092b362a0407582f3103a29ec30f93d4809f06ac00481b3064253b40058a69035e28b416680d9093629f4184912b14f6138c30886a70f222a1c104804f2e9d0c860d78a2d01b2126c14f849f01d62a1c0058a690612268c7be430981b219b424940098612290c004909301b10c2606c8493001629a44c182df150205bc270866d2c46002c53482db04be260c16f8a8102de0b3c06c8a8716fe181c17c8a8285bf127c06c40098012042c5418607150d042e0d78a2d0c162a1a004c9830216002453e849b01b1042e0058b9b14d100260058a69130627bc3c482cf01b251f4aed83811486295c0d782df1502002c534898301b2126c53e81830cda002479d829f134503660058a89021606840cf80d92a8a062206cc00b14d20c2451682cd0216036454481a1033e2a0c3388a7b0c1a049431c823d0d1a471c884430981b229ec544810b0342067c541860d024a002c534866906120bac4148835105a3ecc3c8832114ae0b1c94290bd2c5613f4114894714fd0c8606c8a89021606846b6812486132a2406c810b0342067c0928d6d0311042e544810b01d20c2430b810b15062a24338800b14d2036453d863905d64f1c41588290ee23ecc3978a57061f0b6425743099512002c534810b1506036453d860d213a2a142a28a2d059a03a411e88070d0a138c26c866714fa111c53f410b951219c40058a690a62067c29f8a2d059a042c2db863914864fb4104903f008a187c724410b951214c45168671001629a41218a8681b3002c54480d91306042c18490a910621b544168a2d14d219a4543820926e6182c8c781b10c3e136c542956d14fd0c260858a2d01b229a454486690c72100c4d18a83166237dc54393ed06d206fc3868f7c821729a406c8983059e042c5408a890a620c3c54140d982162a045448a6901b2300454184030c720bac41588290fea3ecc543830f0c0e0b1c2ac872f14ad03665348a2d059a042c5408a890cd22a1c104830f0c1606c45418a85061218e46fb80d9148606fc53e949f09ae29fa184ca870c1629a4166867121524664a668309106a107430f8a570f22507c9ea82af05aa5bda085c50d15022a245348887111224640b883211306060c1678009054a18e485493032e96401441986b10fda042c862863d12650c865448a69150205c48ed93611066295c3f69217125e29fa187c00b1512153c6be8a870c0e577424b8a7d09ae139453f89830612116452b430994d242a441a8791107e082485e42f98baa4fdc521867905f2002c0d78a69041228b416d95e885f319f429e85d50c3e40fc2d642f3884e388a154d0a910621b543108fb9284606c4a6597eb05510bae31c90a883471bcc0d1912c85bf1af414f84a515a6579405ec0bd16210aa60b0840d04321492146c2290e990a1630486d50f6e1fe4b6483450a664362048c7c90faa0242126c5350c0e1884426884f10a21fd440086d52d3e16141ca864084871a2c41588310ea21b54118c813086e4dca116c48f08c20fa2115c357259d087e6418c4c842b0da427b8fa91869081eac186ad2b1d031e06396de83df16dc31c8c7d0f3235f20dfc3d30c2a3084276956d0366168469a929f1722133a091c5f104f22e52044ce2b19f203e46f9402b802248242f281ab108e08fc12c803d0ac65942008c02b002208fc04493d3034e06b40f091f7224e02e450580268113048c0158089033e06fc0238d35035607fc1038d2f03dd))) (q (ReplayFast.packedGroup 6 0x245c48180b31246032430380070cd653ec252892086eb181c064433986720dd424c891c86eb0ddc1d5837512510eae05989230707171406443778166248c1ba89290ce25dd41ba89290166248c201837712220b341648917103624521bbc375125202cc491840306720ddc48a82c70596245c481829d07031e5418a437786ea24a4059892308060bac4148fb310561fd435181750e5e245c2ac82cf12050dd625083398672001c05989230b8e032219cc0b31246001c0058917058e245419c849b123a0d1c16689110d4a1a8c1ba81a10ac21fec3e783772a16269a1bbc0b312460d1ca9343758016245c1638915059e240c11f82cd1aaa24421b9c7f52fca5e342b043398016245c1638915047e0b3448882cf1206001c35180b3124624a42e485fd2152247c41587f50f92267448e84f9238e5f7422294ae81670dd419c80b30016245c16782cd058e240c488891509ea186c5e3921900550ce6059849706ee247419c891b09c603241b989290cda14c41ba86c7000e07bcac5437780160dd624e80b2867302cc48e8373067219b490a891f09ae202c41591db12510ce649480c90c160ce21b9c49f016724840598375123a03ac33680c9070616dc2ed85d5000e2494214837712060dcc1c0891b0c1226da1c0c0b306ea0e0c2ed837712060dcc0648921000e1a4c2ea85b7123a19b407583ab0c160e0448843ab885226dc4924373859e0dca1bbc0c906ee02cc1c183750bb6001c34b85b701d6247429f86130756246c1a19335123e4ef42e787cc875702cc1c1869721dd0e0e0648375123a02cc1c1861907560ddc600891122c259e419e89170cfe0b34a48891f125e26ca1d5c0c90756182c48883b1835e4fda1d5c90301920dd448e866d016624841d5891729f60ebe250800687574d1c0594383a2c20cf49fb81a10c2614fc1c1890312360dd448e866d045a06bc48843838c26246c1ba891d01661284003892123fe4ab448f84ef070613f4ac684c9243e198c1c2d50723a10e0e4908375123a032448d8007255a247c2778f3f23fe19b407580b3142a26d4492853d2456487c48b957d058e24521c0c53f284e43e486f403f922e244401f82cd285a19121bbc6090c16246c600891086eb126c05943739402245a100d019215219d431c8912816724a48ed882b040224844948669033e14c40d581b312223ea40598903222e246c1b1c3690bce4f02059d7bd09f20384246824f01664bec01e42019252248407582011236067c0648f3f0c1219c457d94eb23ae401c48f892509fa14f422686831fda14c40d995d72e4a37ac8ec43398a622442100c92901d624840648339000e513c1af820112490ce68ed88291f6634a4b3a891e8403476c41987ed284613fc4d7891e833b1f9c0ce40d98d522bdc00640c9819229dc027820114a1032606c8a011581013e06c8ac114020364560849b01b22b0414f902d14ee03645608681053e08f40278ab306721a7c2508a87124e05c4064825706a33f1457a40c9a5ee177c6c080c90e1602a4680433981962a8453b80d915820a7c0278ab30d521aac849869709422a1c648892702e2166c5558339017217ea19cc23d25f2489c3c1847f08f60ce44ac8d77292607fe054870a831f08f415f91a72bca3fcc0c7928f0226011c57f40d98d1203641a88a7700161264550836314a2006455c91db10523ecc1b98aab089a07fa1b9c04f1566587c3eb82e114c907fe0cf81af23b620ac3b88a3b09de0e0c53296c30c265d240ff436386a229dc0058499154208f4343966f0c721e8c06580d708be17d455543518d12013c55982f50d860804528823d05d620cc3f68351124e05c49b08a65242e2aac22692f9266a17b4abe43518d1203621a7c61918d1004e1ca8012869b3efc35c433b819e2e7a196c32d06ed0ad627182b4865f17149dd41f9859a07e2195c4530a350c960d68e9a8647135c8b943218a922d1a184c1572d7d0be630b84bc85bf0da44f14273804a0cea110c619206108563049522841309cc84341f98c1607e20f8c4e318e1073e16d943682d30b3c35a404f924e013c24f81ce81b3073c493404f809e127c560404f83e2013c5508927147e29dc06c8a512f461434450889f0c720bac415877121462aac66290b50206299490682c726b64eac02c822102d25562027c1f1147e29dc493804f2cfe29420f8c1f114a228fc53b8201809e249a0f8c20103e2125c550829f158218e410484d7155628fc53b80bf08b22992104c2eb105628fc53b8a3b04de2ae4616832e840328fc53b81f114760b3424b8aa1152a3814271829f19de2b020f8c29f158214c414f8ac10c72125c5508ab903e24adc54a41f1853e2b040438a3f14ee0ab412a923902c642cc1008a64839f2b044c88671039e2a8406784e5286a08248ed8aab10561f24b43833d03e22ae44ad83491476197454a41cf9582085455c8165047a073c06d80e309e108565608215215205e40f742158a6228ec2c981ab036619a44c8882d02a22a5430c83690b8608520e7c209154219c44c88ab902ca18e4b3782eb14ee20ac41a816b059e1e448e5935b06060b545328229237e482481097050e9a073c51d8aab09b609ba104c6711322033c272943523b62aac4158833106a1f2438987912d0e0cf40f88ab902ca0d1c4ad834d0c7259bc53b816b059e) (q (ReplayFast.packedGroup 6 0x626163868903122cdc2fe8b6883130b6c80f945f09fa187c6f5964b175102c6201804d0a9e2c3c5b5849905b603ac039821f18a2171469595dd0c3e0b1cb258a5e80e7100c5b582db009a2c3c47588ed189e16eca38936f1f7220d420d86210c521e4403986a305f64c0c0aa904480e716ec0b295dd213a0b1c0d08d6d14bd0136026908300e50136039860f0d120134058863905d620ac3fa84f901c249ec0d08561067a4e4a058c04d00e6079c34482a52f790136058804d13020134307898b098625fa058c18902ca0bac41587f50c7219c4039860f0d1252cc0588533067a3f2c0d08125272a1264008418980e6079c2a78689010502c631c92412965020e24c80e12f7a00b490482a52ac20d641b58ca72a3101ce075860f03ce153c04186390d0e02c4b35800b2cde0a743d18c0b03425a84065875b036a0b540c98073213a0b2485494191056194c3e4845d176e057e1c68fba8163020c0268073059a2604344808300e60b3436186390a9e458c60940738c7201ca041c0190a9e03242e2840301060b3460940838b8a01ce075860f2bb9014627d86152ed2101c04182d2809b047c0b2860f009a0b4431c81a12bba047c270966b2eae29c417588350f223dfc064404d823e079c2a7804d02ca18e4168860f2d020494854882b0fea156c29980eb0c7215cc4b1404d85a2183c0b286392d02427460f90a909c2183c41587f50ab614cc07589631562528c88f40338c360c746df80268027004c20c84970305004e12482a50026106412484970811004e00982ff083212641248c93092e013454189ed0066059430689f4809b126424b8d73083209240f3843b1d5e0134755930118623aa2026ceaf00c6013475485b322821ba4241847b01460bc470c8eb11d463a9c028893c809b0ca4a5640339506059460640138492126420c8497054a060c2048dd305fe35cc0268eab00263ab4193803303ce10ec75783dd00e61bb483d9739302a4daa009c249093202c4009802307ad004e12484990832125c058840903060a9417f804d1d5635cc22b931f1d52004c75780a506661c2c0c440b1854a483c897896c809b106424b8183093209240f3848308f602c47fd922315d2013490740b19c323ac40af8dd3016235cc0318ead082610c405582f1014a3a8c7538cb904321e82218cead1c323ac40af8dd3016201446b980331d5e212c1ee80730dda1c24af080f105c60bc49d842ff8832026424c824905fe026c04f82f1086211bc24b84090b66062411f82bf0406095a218c24905490bfe12482a5092e106424c82490132060c17f8409086257940c44431813e16ca17fc18301325ab407a842c846f08dc17f44198932002c20c442f9b862cca216ccb9007d106627c849b092e1046361971088130fec0b2890a880317c401f43ed9b9a001a182c3d70c01092630b8687088a08f40ca95d715d2153418284972cde0fb4bc580f304924d64200829b0a16044c1774401a51e3d9c2ff4305888a575c11e819506090fb622295d70a9608f457483ed240a12641c843ed888a575c11e83ec87f720e43d2436786ce0d5cadd838d0bae14f41908cea87e31f0c32982b487d3014cb5b40c181ea030478a43e387ee10ea1f0cc971fad0f160c183c5000d0f7eb8d9278879b02e48c2813300610f2e163948e878728bc1178a6a84cb09941e143c5aeae085a1e1c905125605bc498426584ca2bc44cc43bf88ea0bc4a6a43b38cd644621d5c5db178d0dde271958a867318343fa84e306923a7c94142ff834e084a126c5c7049a5082100c1af212502ce170873e807f0ddc01f83b3125259e448b8377076624a419c9093122608041e183ab124200fc06480b312460ab4488867905b60bfa19cc3b3125208041e180c90756248401f80b31246181c1bb83390cd60684b16884d0c2a59e448b883d0bde3fc43ed85330c9a0cf44a7891f09fe2caca0a83be876708041d980c884030f0c1d5892106ee00fc27d80b31246032430380eb09aa038448f960f04b6096422394af09361fe4494883104010f0e06480b31246171449483af8b8e0eba1dfc9132a6e24721d5c497123a00fc06483770166248c30a92d12b36245c49485c50766135c48f8459017e245201fc91b007e28041d5403f8192245c48d83ab06ee0ce405989230cd60efc49084df13ee3cfc40c884d007e0f0c48897bd0c8a3e9c48e861f0c4216dc1db8bd912490f0e19c80b3124627dc4268377062a152c1e08913282a0b6c20084ff07aa247a1e0c23d205d00fe06489170166248c3038377067219ac14f89130cf2505416d882f293e496401f84fd124a08a448f867f0a8a3bb44a343bf9236127c1d5c0b3124603243038377067219ac49485c5215220ac41687f513ee202cb15892109a6138c48f891d01c2111c1558ecd295e49ea1bbc0c9075628041df9757122e032405989230c0e0ddc5b889030cd60f04b118912878303241df89210166248c303890306720ddc48e913f0f125d5c48b83ab16e219ac14f823d21ba4f9c7bf82d5122a244449695511fe6069c3bf43ab8166248c303837716e20ce41d58928877f02cc49180c906ee2dc448e8339076624a425483b7937a001a1d9c0b31246181c19c83ab8b8a57721bbc903067202cc4918499000e0ddc2e486710192181cbf5849712410dde49484990016) (ReplayFast.packedGroup 6 0x1ec177806900c60f4c17f90d71b5101de24d84ef00f60194031820f063a01dc0a482ef1abe043c193806500c6109c0548d64821f0b6446c4077821e01da18ec0eb00ca019c4768a5f153623fc30482c7241a19b4899420f91c60c74470410f898a01ec277971100d2018c34d8d9e80ef564c1ea84ef00f6185c087820f03be009c19f8b8d00ed0cfeac983d5021e418a107c211041e2e34199c25506290ca612291f6864f0b64468431d80ca019c46d88cf237a1ecc84782ff236222fa17fd50b01ae17ea16bc2ef1cd50b4e032806900ce238c46c88fd20264832146c06500ce423c14688df241a2352146d01100ca01a48f142859f1a08ca141d0491ff619fc9bc8b7284ff483446842258482096a101c399000d052e45386792b5d03a60fc95531efd02c650088a480e7018c0438c010c721a243d1966f053a035c6d18d3f0bb9013e0118e1b194d00c60278abf2126542c0238681053e08f403980b1034e073414b8293016e009c928931322fa2c4435486ab0062565c0a582c51f3604e410780ab01d1052eacb82030576052405480a101d334046ce84a1181100c60278abf01620924340823d2126069ca85829f039a0a5c05b8030816301cc0278abf2126542c02381b503264f8c58886a9305901ce0278abf21260a7c1a8404f816228e403982eb106a1e44166804f05aa052c17d404f80e602c4074819f03420bac4158751047a0afc0ea8813009d052e117804e816318e40a58225024a068405886710d1620a47d9827f0e5e3f2c3038c5a84ff18e40a58225024a068405886710d1620a47d9872f278d02c60a582250a6201cc31c80b0844b14c455b82eb106a1e444148fb30ce2052c0398639047a1cbc8e089c505aa378412d81a11f961a8c17d807f0519052e112814b04fe0bac5548a9f1056135c04842258a622adc11e863905d620ac13f873d049208946248c3f21461f5c0658c4f04b613d40d38bc904d33e34b28422586722a7a074c0e9044a4c9416a8c291879089617588350f2201cc51c804f007e073e978898e81d303a451c41bb82e2485a074c07305d62aa455b882b059a0134a4c84d7092e2a7a058ca2318aa51d416795dd0c123222039c81b14e900d63448019016200d40398164816306ec306804d003202c420180e9159e2c0433a85c90d1620c436a8b27162a53bc32340e98376013401a80b101d22b1c82b8671039d03a62a78675039e415c07441cf89fa05942a781cf0cb25d020e7c4df0c1a13e42e4834508461a2c41588330f6a1fb41f595b300d6058ca9541bb809a100c517801902ca00d4344807389f2104201ac0b1080603ac112803515364b0c0dd8b6b11da30147d685c92dc620ac41488350d461fd43e487650f22116c329865700e6073c78d94632a821574801857b083644da0ddc403006a2a6c05892c301d6153c30696e301d100d60588035037655ec9e441bb8162153c0748035068e1b5c32985c9215220ac3fa855d044a20d43c880eb28ee1a8c4148765087e195c201816500320134517826903761724201816505b63ee421081cf28c6140caa090030c3e13f40b18229276e516c10f88e884d30bfc5b441bb868e1b5c32985c9215220ac3fa855d0f92118c06581a1106a1e4441487650c9e100c0dd920914b100d62018a8b04d2172401a42698162153c07440358c1a03ac0b2811f009a415c1a28423215251bc41588310fea1ed43d4833f05060f941f583a9082600d403791ab070d089607580b108060064026822504d22f6c5768b4b179a185c33a85c9203220c41428bec84d3100c00c82691796172446689e528ed09a62a793c90b9203a2112c0b1003203ac2018bdf28ca2a6cb728bd0836f3e9440f963683130b1c52d40b182ca00640268689016218340c4849901d61b0c1c190a92bba20ac41482c71f6606dc54d82c71462185c4d3933512f22ce4b0f8bb0836f18341a493c906e6297a0c4c499003229b433880eb0162183400c8349031208945fc91db23ae20ac8f087f50f92032cb6b81b6831302c400c80eb03122fe4112c5c50b2d06263068349255219c400c93c90b8a476c41588290fea1f247d98765036e116c32b8a5516a60624280937483130b8435b8269044a2022058c6890032100c0b2804d0a9e02c45ef8aeb169212645ed91db10523ecc0c48b87183a4dd4b0f84fd17ba37ac5f085bb1825062630b8a0917ba13fc00b8663137502c624c80b107260134075818905a506ee3b882c705ae58dc7d283b303760bea169c01902ca100c51782d3187e2d9c2dd947105b620ac9b7877109fa13fc61c84ef1412489c5d381032bb10b4e20181650032476c41588290faa3ecc1698b6d1182230c2dd82ff16d213fcb6e929515f654c4a11862902b24cf217fd1db106a1e445048c1d166e3ee436d95db217a187c27e81630452516c10f42d3a3b620a47d981650806006416d961f05a60b1c17f8a09175a51345d742ff934e2ea2169cf1b0c3e516c8ed88291f66505428184fd10661fb4b4a82db2c3e20d43c8882b080605941d994292a82058c114821b043e23a44739044843f13bc4a3909f01990626201804d145e1514058840302ca1a2430b81890c0e38cc62082db23b6005c36d8e09189506260c480eb070657720c4c0b10032100c0b283830c2e151485488291f66062427f801729f1))))) (q (q (q (ReplayFast.packedGroup 6 0x162708093016201940348063000a237c8f187dd0e5604b40b68860800b02c404988a50006019403491bb02de1c8c3949011051a1e3c8f18005018f080414f8574800b001417e4093812602c444240938126019403380d3059e13848dd87230e56423c90680e9021623cc09e88d9018e240209ec66b169d04d60f0861723ee470c25f82d5257617fa085c0e900ca019c04980d323761c8c847920d138a2362074c06500ce024c06991bb0e46423c9068fb30e4e1edc39584e1059e2294034806307ce036407489c509d2235c45e853f06b60be2074c8d1018e23ba06cc66b2835034e049800300d2018c06989c510e621ec1f387b31f6608fc8e082d5114a508444e867f089a5dfa069c093000621bc04687710f12576c0b888568127185c45288990d7a5cda046c00301620194033886f241a21c203bc06500ce4832001c8a50162127c001405185b6003e032806923c640ccb0f400585b62312001c08d0006018c033823f000a542c14f800f058a024c6c4400f8d020a7c849950b01ba042c03280690576036473f4005800608fc0a582590d2a000c0a5920901a6043411f8c67011a003c03b806900c600140748135014e028484c80a903c649440288b731a9e365c65780f90d8d03a6904823f04b2043463380e903ba04f414182f1057d0a0e11f81e320424944309909122c10776034806300ce353c6bc8d8d01ee0aec42e82db1b5103a6904823f01d24f145b940e9821a08fc9898fd52f2a40841df8b72800b000c0a580d3021a08fc633807700c6001409a97951f1a03a498981dd004d03a60318005013201a46e08ddb197e03ec04e80e91be1052e00180d3047e023400780dd2bfe024c33f814b113205c442c41dd83c60efc890414b80d2018c0338d711af2078c15d93132c09034eb9e8002811b000c17f8b84801f000c007808d170a237a046c00f117e2384001806500d2018c26a823f23c613fc3ec87db0faa1edc42987e90936407c46e82d505825e6c28994dd021a107419e805111b60f9c471400f91c2000c0348681053e003c46f95e52a6e032c8ef88dc801f0914032806900c613bc0888e7f1aba0b1404d81e30bf23514728400380060a7c001800f00ca01a40318d9f057a39fa001c00f00ee01a403182ed011a000c45488bd05b636a446c822f013a3cc2001c077001e0234176806500d2018c033920d05b21dd43bc8e851e4236a4650875310aa04e409a8dff1d72000c9ba81dd0295000e0328067241a1ddc3ed806909fa000c46391e32b262312001c06500ce48343bc88550ee61da416c811f0cf2517c30f823b058e000c14180eb0a1e115c06942838d4e1814b2a408d80ca01a445588cf11c222fc16482e10e921ddc3bc87db10aa478c80f88df09fa564a007c07700ca003c27e808d050622ac46788bf05921d2485d93748507023400784fd00ee019403180670296220c90695af0eea19e43a981dd83f2232a0a5c06500ce052c454408d811a003c9ac80d98d020194031950b01ae0a7c11e90931aba4c4c7ea9020811b003c9ac806500ce023406c829f1cd10366467806500ce0bb445f82e11cd5023600793591106019403382d905ad003e03b80d900ce02340ee800f00c6363c09a8ea10506233c0b8885e8507019c0ee808d001e018c6c781390506542c17688bf05c23c8a141c07703ba003c0318067011a363c09a8ea105620b6414142b1916a22ac0b8885a83bb01dc032806703ba22d445588a9241a1dc43c493fd10b50776031806703ba297c46784ff11aa23640fc87550f7246f41e988d083bb01dc06c81dd09fe019403382c905621dd43db828311be238c1e991bd11b50a0e032806705920ac43ba875300c6083e0fc80c883bb0234007828303ba083c15ec1392a15077614181dd041d0a0e16d90ce841f22fc16c88bc83bb018c033829f1b11043e33e85d881d3216c430822f10c9023e31080c8811b003c33f80770bf24f6415e400f821e17dc0328063001e359c74c820f013e3a4c04e8e790c6e0772007c10f00ee3f3407480ab0506027c007808f011a01940318d571ad635a46ad91430afe453a141c09f00ca018c34e8d5c81d3019403180e91aca3a5c10781dd013a39dc31a8e9500ca1a74740420f80ee0362074c10f0bf201dc06c80e903bb0b4c277922681d3144421381dd01d2236c27f8d3111bd07764578d3109fe22ca074c06300ce03a2087c06500ce39bc98c8077013e39b498c806500ce0364288809b1cb90366032806300ce238452f88b5241a1dd43a981f911fd01de03d81dd00c601a406c807705de36a203bc06903ba018c03d8077021e36d203bc07701b201ec0ee8d632092083c034806305de36a433f8283092a114408e428380d2018c6b190491a9e18b4047806900c615ec2d3971f1b0d043e107810e83bb083c06c807700f6077498c8283063a4b92141c28326310c7608e80230172029c91c83d683bb19fc06c80770bee0bbc0ee925727b24eba0eec20f00f601940318d6703ba35aa107c0770a15036603d806500c6019c06c831c83bb1acc6af40d9841e458c03d806300ce036415d869b1b1103660ee810d00f6083c8b186151c8e4d5cba6856f00920362107c20f00ee01ec8e081e126322e845b9868105e10c760f08d58841f01ec031806900ce07846c6410f8d6636ca03bca0900ee) (q (ReplayFast.packedGroup 6 0x74c7d0819727b9052eb838abe827b0f442a941399fe60f7c8df412f8aaa1aa4b52412d825a05b40b58bee825b25440b7896482172a341a48a9881a746d451940c7832a3ea2062c1a70392077c99340b198322922057ced31c8207b476c409389420a92046c2752b8101de03b80a11d66028c79580991b46018464892f7003a007c7708df907224e942bd86ed030e1c240009633039638dc143848b0b5101de05295ef2e2e001a039c20527c5019e00181c680cb19b48a440638a02189c91b400f89c2059c2818514800b19c40b385032155000e001800510560232002c00f00ca019c3b88005241a220a002c063001e0bd44d38073000a018e3a8800f00c6019c06481f910fd001603b8005001e0bd40018689238208fc8fb8195012655146b68ff325d209ecb21978a812701dc00281a7015e57941248092815f08fc0708a0b16ad01de441877100ed024e00782f51cb6000a034c27b2f1500160018093000a01a4057853111e901de03b800e815f000c00780690126239420188291f6600143b8806500ce19c4906823d11a6470c0f082d5016223da034c8291f66024c00287d500ca01a48d780af018a031c44a800f05ea000c34481a7035a405c6dc89950d85031e3b8800f000601940338671241a23440f0832505aa02c447940c580d201943ea91af0ee2003c17a800300ce031409288e9141209fa062c06900ca1f548d78771001e000c03380c511f6483420188d5048a07846b697d5241103164e282ad018a1994887825a818b0f4c276969326fe5bf4062825a815f00142988002800b1f540328069015e001444891af018e22bc45981bf15a1031e3a8800f00c6019c10740af912202bc3a8800f00c6019c107806900ca1f548d78771001e019c45788b3241a22a435f88bb10d6181c4f740af8ea2003c0318067116e07e4480409390523ecc001800f0cd2024c06984e3015e031c0cf88b7059a5d82063c7510342031c45b806900ca1f548d787510342031c4598771001e019c90688a901d221ac4f78609117502be03480650faa034c8d783d90ee202bc00782f500060194033819f024a23ec504920d11ad02be03480650faa034c8d787710216003c17a800300ca019c29881ad015e23ec9f4920d0c3e235cbe681e1047e5f9a085c0650ee2003c00180670a6219c490688d703c258d416a80b11201034e3a8800311ea067c0d080c70a6222c2063c00f00c6019c166975281271ed40498890801f000c007808da03219c4001407385d6000a007c88510561fd439287510faa003c0468072812701a4031860d242101ce0328069001601cc47e91af23c6031a039c00312020064b3581a10f4605d446c806300ce01cc01081a70db20a8445d82c903f501ce0018901003259bc065966b0f46019403181b51b72024c35186a10c1a04bc479807310f502364148fb310561f5441680030cd2019c046800b0a62067c0d088bb01a623f469a920111e6123c43d80e9846a303c7ea40d3847e000c0328069235e5284063c8f7094623fa046c8d9000620ac04687d50ee21d44032806900c6019c298966b034222ec16482b303f6195c3508611097623cc2e688fc811b000c298877111b2023406388a6811b019403382c9056608ec465400f910a003c0018019011a226a058c6b7284202c2063c06500ce46c2058c61f2e122272046c0030a62000c00c808d116e50240cf882b0faa019403480b1116646bc45880c7115e457c36091e31169031e034806510561f548d788b10f6a46f491488b4816320a47d9882b0f6a02c445791bd13d622d2058c53f0006287427681c50c3e49dca70836c811b000c00c882b0f6a1d44416806900c6019c305808d034207ec44d82d1059221a444181a5047e22641f394a1111a24bc44a408d800600640cf889a801f221441587f5001e181c0468093800618e4032806900c61e8c14e823d2cd659bc0d381a12466156c44e85330d0a199c0498e7f1b3e04e45c740938d0a56646cc8026811b153c001806500c6019c0ba87a3053a59acb3793e31b124c24734400f8f56226a002c19f000702c4442808d000a003c16788a500ca018c42d816b0006229ca3e87890e4a46ec09688b509ca12944584003800a02344528003093e22d2001c005011a08f4452829f0d02216c007816b059e000c058806500d2018c033850d2376060c39187291d5a35cc808908f0f1e4c4c8f1920d05fa22cc45482d5031e5e5460a408d801e02340b58858811b003c16788a500ca018c04691bb025a226427280c6811b1ca43c7808d110251f4007408d801e0b3c00288a5000602c4032806300ce1a04064822f03f208e43a9878d05f60b5414f823d1ce60a541499197031e5122007c00310d100160028093114a003c04680d309362a6a069c8f901622384167806500d2018c21f86ef02d6218a063c4a51121023624f88a480a305ac01f400f811a1f6c0078050811b2294049800310ee019403491af093621d2028c00310da185c0028879016221c404988a50eee214c046945f03c2187c0368dbc801f024c001887700a21f6c007405180ca01a48d7824910e9003e3bb800e800b024c00180b100ca01a4002887110ee478c02887dd10da1de4007c08d0126229400180c6800b024c45280030162001416582cf119e237c11f91c11bc20b54a85800f117d) (ReplayFast.packedGroup 6 0x2e2c02e8bc2850f0a1c4d082cb15bd0a1e16482d11391099e4c48267050706bcb6f426785a228ca10ecba907e22ec20cbc29d2cde1e8c0cb85451f1a02dc10e4197acd6069c3d18196838b59ac0d3829d2cde1e8c11e965122e23e3208bc125054206b4302823d238207848fb82d5187a2c6c27e861f0bfe5f340898ffb240900862a6802103c608040e2811682df097c0b28a7302de099c06482db0c6a3eda133c25f04ce0b3caa091c90f15099e0b2898c82df0a0c16d825f02ca19d4334868b1f724dbc4158829106a20b430f87650f2205bc17d8719139a0b3cb258a2282df263410d84fd0836187c16d82cf28fa05540b7862b0c621d1c0fd8a912d562a9a0b7c785102204740b7805304cd0a0e16d8281a89a032213fc66d154609f624c802c84f35a8cb8342758c6a18ec78742658f4e047212cc2c72e75092e277861d010e0f3c1a98404848f184c967822385e2384a0b9c6210cee1dec80783b3253a43cc400881902c233b4321822302e508961179618843300b410bd71b2131048610c8120841f10fc27f8a1f2779081611281ca8403092cb4b41e98342251a057ced3015e07a46c941ff905a1d1a0fdc4db101507e68688dde80ef01dc6bb41ed8a7e0df47c781a10b6e08c20aec03f02ba001a0e7c1cf1e1907767c5930a839f25d449b4129839e00b2038c6210b7214d4303825f05d601c4a1181b1213a2c6c418857910061b5484b85852996102c09441db89fe40220ecc53d0de216b20adc35d02b5057621785f1042e0e9c1cd815d1979074e30492aa818f08f406280c6839f0d9c967400380060fa20e4c0030551071e0019380832b000c8734173800659a20b7c003262d04a600192808243000c874411d80061bf206dc0030df102f600187ee80d3000c822404f8006411a025c04b0bae14f419086850c26458412392e32b320962025c5d7075900b60038015817a0a7c0168015038e05cc29681c9009605bc2f1819d0c5a00fc02780692c7e395a027c16f009602f401681c90252002c0b9938f053e00542f180110c26185c064803f0c2a08f405b82792b7e125c6128f8d1a9203740274069817a0a7c0b7804b005a07240948173271e00540e385e30a5a147c7c48613007e185411e890d0d663524612846901c6036c0344015805a05cc9c78615017a04a412a829f00963a440b981290d0a05bc05e829f04aa00b49c780110a8a566411e92f9023a002c05585270a5a072402594e52c1616ac6be8277184a048430b85eb013e049400a4173817a04a412a81c9053e012c0b78dcd00161794878819f0c36584c11c8cc08253072401680bd009605bc11e800b025205cc9c78dcd226a2d0429e823919821b1c0e786af0a5e06520e7c529032b56fc65d4173817a0a7c30985e502de012c01681c90252184c05e829f0d0e373428f852d039e35f46e8827d080104a602580bd053e00b40b981c902de04a42f18dcd0a3e48146134129805a012c05e829f038e1a1c0b981c902de08f42f08dcd0a5a04a40c681932b7e065414d4129817a05cc01681c9009605bc14f85e11b9a149c2968129036a427c0ce938f015618140d081d30c2a02f414f802d038e002c854882b0fea125c0ec80312466440c58241d9817a0a7c005802d092e071c7b8899703b1074e0e9803e83b342a4aee88290262271cb948cf3258104a605e802d0392012c0b7829f0bc20c1c6e64015802a04a20e9c00b2c2635f46f980fd19f1073e2d785ab04fa2e5a0b9c0bd053e05ca0e4c0bd053e002cbd4402d817a0a7c025816f047a002c255802d04924bec0c181c904b64bdc0e7819d196610ecb6a85e4839f0fec0cf81f88393002c255802d0306324412a939708763734659856303f102f6025816f039234040ff80bd03a602f4025816f0392127c0e740bda05a02f48b78047009605bc0e48d01047a1a1c1a881a30876565c989831483471a1c11e81a2817b002cbab80bd03a70724025816f1a02184c9c740bd82de012c0e48d01205a14ac0e78ad3094a02f20e7c5e51afa03920e4cc9122dd03967ab8d3b1eb9012e072804b09360762025c23d0392012c12d404f96ee43ec01c91db106a1e4402792a9039e29d2027c3f314e642f4530404b847a039402781d3050249a4124804b03b5074e81681c981ca013c11e81d3051e07220e9c01100160bbc11e8299009e039411e82810393434487a40e5809e08f429f95be809f013c14f81ed0bc607b40e9804f053e08f4005868501ca49ec0ee970d03921644024823d0bca566484d41dd853e002c93d80490d0a08f413b85e50a7a55a416f90d12b8a43e2072c1dd02de013c0e981ed01ca08f48e386850b6e0a7c00590d11b02492c0cf802b16c65714a5883b90c3e0b54b0980c914f22b2c3a040e580921a140fd980501ca14f4acc41fb809208f406d846b1a7907e61fd8265009a242a0f6c1d3047a3d4c0e9804f02de317c11e825b053e1a1c255823d0092350424a85211b024454ace41dda786074e343823d03a6159c333882303a7012c0e981db865a44b20e9c23d049249a2027c23d03a6522412b81c90d0a08f40ed804f06a22dd2027c23d179e013a0e9c23d04ae08f481e8687052d071e31c90ca82df05bc19a83c0832f08f4b28419585aa048a0c7cceb0a7a06d20bac59d2ed9048e091803e82df0e4411e870282cf))) (q (ReplayFast.packedGroup 6 0x2ee5568aa70b8a2ab404a8aa70ce2181c91f868b0c3e20ac41a87f50f2202ec0d880c7217a038e52e964b1551031e30b8033012a2ab4338840300f22f745f985452e12467cb518ffb0b6a0c34a0b8a6c817701e45378a49155a19c434588350f220b6cb7b8a32812b2ab404a80bb0a622a9a05dc095155a02ec0cf8aa68177025403c805d01762ab417588350f2220c436a882b0ea218e40d080c714de42f4b7b82cd05aa38140fb81d5237e2a9c1188bc0818f025403c802d0066185456c8433154e0d7c11040bb955a2c8429f9079033d025655682eb106a1e44415863900f200cc04a81a101760174537823d005a0d543c090bd15320ce4546861515b2304451980332dee297416a82ae81772ab431c82eb1056025401981a1055a02ec0d0861700662ab417588291f6620ac3e487710fea18e411e802d04b60d546b680cb01c6087416c84af02164fe205dc1a10066312c11e802d06aa0ce463240958a9e2ab4175882b0fea18e403c8033005a025429a9271213a157405d86050dee0cf43ae8ad8812b01e411e8033155a0bac4158639012a31fc34285450cce02ec30b879d018e03146328339189613ec56c808703f205f4afe40bb80f22fd441a879110561d4402e8b25217a183cb7b82cd2a262f0204acaad0ce200b41c9807900660bac41a879110621b5441587510c72047c303926d01760174a2386470c4628cc01f8a6f2a660b3404a81fc81772ab4175882b0fea18e4303867124da0cf4019844b0176042a071c079155a29b495b8bdc80f3038c0968535155a006403882eb10561fd431c854f2cd6068484e855d0c1e0cf4592829d006601e437b412d955a038c00c854f00662aa4096800b2cde364408b412d955a038c00c86850c7219c40198b5d2cde59ac7f78a99282e2a3208bc6850f4659ac60586f305aa057a071c0e3022e206c52e4117822e032455685bf0259045e08b812d954e2ab4005819f1552049e0d59572822f2ab485488310daa0324553800b033e038c01981a5289a188416a8a5d154a06cc4a182af027a2a32071c00b155a00cc55380e3054e049c854882b034a067c08b84fb027a43bc0d58771006619a424689df2b8a03ac189829d028e040c096880b0e922b343058b7c825b0b245194117954e2ab40cf803301c60a9c09390a910621b5441581a50c26045c115848d01d604b41648b1f164a2c34a0e8b22825b19a4702880a822f14fc3098116824f14fc3098b311bee002c1af8357022f49dc18240e38a622ab2056d0a910561dc43b680ad2db102ee2b0833d01765eea069c61f0c42052a058c669105620a441a880b1f661e448c993e8815b187c093406b8b9601aa036c3490abe0ad2035c179000d00ce0ec84a1015a2ab424d800b005a001c0198989154e29bc54c8be7149200fc0b58347019e5474a3e405d81a62aaa019c0b1035e186c02e8d3725d2056c071803280bb032405881af00d6403405881af00d60d3c12b802d00ba07ac01e405d816201ac30d811700da03ac005802d000e01745378a49154a5d5c16d8e70822f002c01685e31add01ae0588117025a001c016800b03fe099c0358a9884cf182454641ff8b6e1704b778aa880d719b402e880b109a02c40ec81eb00d631245b4937b17b901ae336842506860ddc975822900d632120ecc0ad155904b605684a1155902c60568aad094202c208bc9f91872139c50240b1815a0174022c00b005a2ab40648a4914de034c26e8679008a2aa430f85d50cfa0762056c12d022e02b402e8989019228cc3058cef2bba05940588275154e0a3c143412d8192258c5f384a3005a099c524411783fe04b4146860705d620d43c880ad1782045c50b91a912d104b60ff805d19de04b45f384a300590a362988a13015a2efc0ff82eb106a1e440cb8bf12352259a0ffc53103fd04b6298812d03ff0594553412d8a6202b417588350f2204b45df8a1318ee4f9c0cb8bf0825b07fc17a82eb106a1e440568293025a576c1468a5e85272724508936112110a3617588350f224f9c52e41ff805a017408b8cef0393126407541178c0e065c5fa40ad8ce2017411f81c90a9e059431c82eb005a0ba441488351f661e440ff8617238207846f0872f05aa48240d08f9b1f96181c24e8183022e10d4056822905f62fd20ffc1c902ca0bac415875105d200b42a7805d1e2207540ff828d0d420a4c0fb91b515550a4e4a984a3133d0a360e4816505d620ac02e83b329322c920ffc1c90a9e3c440f1816505d620ac3e482e90c7201740d08a6f024a482406585e717ce5774137855708c62c620e4c0c9050e0a3455382e9033e40fc2988a330c16262444983930ce219a402e8743155216fca2881ff03910a3e2988a330c16067c0d0866916b206c4546944f15510a3606482870ce219a402e828d02de067c29881a101a629bc519824317d205e45f3428d81922a9c338819f0a6206845378a33149218e412142878ce2001c016800b0b96099c5bd8b4d033e14c40d082431599099e00385cb001619c40b7819f0a62068453782431465017602e8aa704ce0a1c556426784ce01742ba816505d618e44c482cf05a2099c351829d15de20a47d986710e5e5bccb6f4287850e29bc1678988850f099c02e82a30ae9099e4c482cb14b901761338721050e14c40d7828d0596276c02e8a18851b) (q (ReplayFast.packedGroup 6 0x6ee1108607043a013459382210a9e03bc11082230066087401a82eb10661fb441587d50f9218e40dd89d909f62bec90b84ff287210740b1921d05aa1b245364223843a00d431c80970a9e24bc9928a2113b25fa449f4221843a00d431c80972bb9087624e802a842f135c6774097842a025c5c48689042e0bac415823d0c720ce44f8802b132e18540c6c49d15b1025e4f082170d12025c816927b042e18e4175882b0fea1a8c0d0855b0a6608f497c803300564274018838d0ca61f5410a86a50d1206348d38103096e127402686c322c613fc11e8a9b06722c3a0c6c2170d0a333a04bc217047a037406b809704aa09a4012818d055d08664ff93a72bad063613b8568812f037410b823d0d46153c8b781a1036a064c0c6909d012e00c416a8685252e52242458fba842f153c34482a5042e0e0c201821513e24adc5c44215893200aa103c4a3005507fe2a785330a8a1c7c2ad41fb8c1a15920f2c3570a7e184c0d58fd5046a0c1411181e483ef14c451c41ef8686001a0f6cc7528f23172008c00b005a0044be541d98016092c18a41bf83c25e3c11941a585a253120bec11103c2081c5044015872600520b7c1a72951043e043800b0c3a092caf8810e82d7002c11f95e5079a53d20afcf551ea212cc73e415b99a612cc689414b891a00aa035d40b1286085420d821b00d500ae016802a825b1b0ca34410f846e009a085c0711771039633087d2815b001c2b880e50a8214f41c8405d89da00ca015c06d00ee01740cf810b0ada51b40d981ab1f5214c40058689019202b4338868b105a043c4cc812d0056265a096c531033e06ac334874706c62baa087c6710d1620ac4168531033e15b4a36853f0cd2182c4f089810e8e07ec5358573006502b603680770192067c0d080ad0ce2090a056c06d001601dc02e810b0d12178c0cf856d28da184c29889e1144e02b40158a28821701dc02e806d033e184c29f800b000e45844e19611067a0dbc7ea8531033e06cc0d586710d1620c436a882b0f6a20b4309853f0cd20324702810b145629ac0a890d91302136411a803282170324338810e80ef001c2e580c880bb04b4085806d033e1a240af807700ba178a03bc1b30c264e3c03b405d80da057c309938f00da067c0d981ab00ba052c2b6810b02b6001a0afc06d025a042c0cf81ab03661a24003843b00ee39342b685e30296056e6488d00829716546d84077800e45848988076825b01b429886710d1620ac3e4810b001608e4096814b21ca3caa0a5c68900da14c40cf81b30b4206ac0c785e2825b1a24298819f036616840a581bf0259052e29f86550bc62834019412da14a00ca00bca31002e28d2087d0a910523ecc0d08243144e4dec0c78a3882171a2401e406d80da100c34485e502ca001c2e4800b215220ac3fa810b01c20a9415597dd211a183460e8f4a8217001c03685c9215220ac3e484030d1217940b2800b06e2043c5458347133a00cc5c282ed0215043e2e490a910561fd4344860d068a5b9c2b08f57034255dc11f827112f23daa085c371183a3daa071c6071cc501b6036800b14e60b341638a37134e2982036ca4d23b620d43c8806d01c62c1caa040e3801629ca036c00b14e6002c0b791db10523ecca2f82db0c3e002c34482a513ce07bc2f2926480d7502c9338155009d0176309834d04f10156bcc94d2808b00fc86b8e58806700cc537805d001500ce02a8aa700ba01ac01981eb0d1228cc166804480bb1284035403381c6292403682f5155203249bd862110a21b54019805d05e628ca019c06b006630045e383ab151a16dc6a8800681c701ac05dc4a1005901b65538055821601ac019806d00aa424c0d68681047a542c06b80331f1a0ccc989823314b9015602a8a49006601ac2a782f50d0254dc849950b053e037405d823900ba44b4379849f2b4203ac16a83e1059a28ca036c06b05ea00cc16c82c700da042ca9b829f017608e402e849f01d60f82036c03300d6038c00384a702161a0411e829f1532043c03684a901d501b6035812d2a16032c84981a1058e19ac16e877b0ff21f2c0368a8c825b153c30386f6821f13ec30e808703f20c52085c0551491038e02a8393002a2922063c61703c258d403d88c90421015606382cd02160bd402e8055017601ac335949f01c63832063c10b14650156019810b017601ac33582f50c2a566c7e9805d018e0b3424d8054818f01ac019959b018e187c08582f500ba097c2a78b250c422c8c33e85452e0e467c0ea96a3204e5f8c0878adf0d320862063c10b00d628cca2f884d018e09ba085c0c905b6042c003824d025a181c0f3867904be0bd40a5410b82160b6c5468033055a09b40d081ad034e4224ae18f39155104b6035849b09a6042c03580eb0d7a3f94546410b80d6042c271849b1531042e44982f5019218341ec803303ce19e412f8419021604b4033814b8296269c52e414b8cd60b1c40588210ece423c0db412d80d60ebc06440e397ae129454c40c7893603aa05dc60f0c0e2c9204ac5c1000d01e6065857c80d72ab404a8a490cea01e453780c9017619a4298819f00ba28cc0d082db04865bdc7be85cb00d61e243c6800715321d4436a81ed17ad02ee0648aa700f202ec02e91b5155a02542e286710d1620ac41487711f661d945378a4928be4dec30f81b701c5) (ReplayFast.packedGroup 6 0xb54aa390d680db476c41a8791033e06ac298802b05b6174c4b5870f02d207dc514824712f50166015801501920874557819f0a6206cc0d58a350c160164036898b294e01c616891d680db00ac064821d002a2abc2988a350c16067c0d581b3112e052c0758a9b23ae476c164882b14be1f5440d853f149655cc558944d284653ac16a82e305ca10347099605234e071c1c49603020610fcab84059946a182c00a8aaf0932513c0758ab123ae5134a7582d105920b5420e898b14be1b2cb02403189322a7200cc1b3033d005602c8019002a09240184069a49a27ca02cc06d0062153c3448013002900c61c180590062005400c806d03ce01a43388b6f11e22f8c34582db105620a441a8fb926de1dc43b287910836269c5d795d92c6e576c7d2814f031501a602c806d006200645358031002a00644d390a9106a1e4441487651f6620ac3b8860700b200c40b28015003201b43348c1d27d24dbc30f84fd28b601a459b82c72bb642f440581630452087c5bc40698062006402c806d183a5134338801503ce06dc52c40598062005400c89a7006200643448059070619c4345882b0fea07ec0d0834909c61834b7597e480b30164018801912f20e0c018801914da0b1c33490a9105620a441a882d0ee23ecc3c8977905f600cc1148165002a185c338830f250a4f1c27e81e880b3296c1c192b6806318e401892b700b200c4034806d14b101a633880150c2e0bac4148fb310561f5403682452c6a07848fb82d502062c6c61e861f09fa516c2ff83c9235e00cc0be8135022604940d6940e80b301640cb801480b31a2401882eb10561f243fa863900f2005430b803105d620a47d988310daa18e403680690d4a1a8426984d700660164a408be300e22f843428545017a0a2c04881df26ba187c8cf83d5047a53c205ec23d034e06b4728409189fa005417588310daa20ac3b886390516251c0ea81df04520334a2380a71a8a1acca1d4059802a185c17588350f2220a47d9882b0ee21fd431c806d250a576c85e8059061e13f40b182290c3e156ca2d81a1043e0492034c2eb105601b404882c7076623c41758059106a1e4485e821b10523ecc942841b002a079caed815500d1024615382eb105600545f1807107662f847c986850a8a08f43ce809080f30fc403c81fa806300c40368a8a806301b401880bd002a038c17588291f6620ac3fa8639018d02f6018806d01c60bac41587f50c72005405e80bf018a29b4163810b153d031611e879d2cd606840d3855b0a66594205fc015017e59ac0d3823d0f3a3ce205fc18914d902f6018801505d620ac334882d2ef200cc11e879d005601b407187f50c72185c05e857b28de48cc19e81a104b620dc19b8f8d2ad20e2cae240bd80620bac334882d2ef200cc0368a9f047a00543ce80bd106e2bfc0628d3e817b08f4175882b0fea18e400a81a1034e07fc7288685153d00c603680e305d620ac3fa882d0c72005433481250342156c9198533006206b40d380bd2ef227dc4058033153604c41958c2a817b01b40928015035a00c4071863905d620ac3fa81a10ab614cc919923512ba59bc34290f8806318e403680e305d620ac3fa81250342156c2999233002a06b40d380310d0a5c94106408583322f24013406d80da00540158499080609b405e80850f460a740728ae4817b069c15694a8810b005430e8403005609b42a7868900da177411e82eb106a1e4441587f50c720214072802715ca03cc05e96df2382078401891f70342095416a8f9b24e248cc08686a3093a060c40785f105fa255205ec015080600ac036826d010a009c0798687047a0734177829a810b18740d6808506c2281c0e683b5042202ac1778da1043101b600a802b0932100c11e82eb10561f543e486850a8a199c21e80c500da00cc05e81ad010a25141b0825b22de0ed407580ab07fe520c1e492e7153502f600a8403012f08f434285450123199c0628f3880db24d4728403589aa024200ac06d0c0e00d400a801905d620ac3fa863904be153c344966b0f460a740d096a1036a4f8c9388561000206140c981dd1e3a177404b87450f4e2c2431c8f1d05d620c436a832f1e3e3e7c2ca8f18812f0bac41587f524e2097c0e1406d806a005400c82eb10561fd431c854f00da59ac3d18ca727c63e3404b8b2f04ba48ca04bc7a32cd6329c7c68117005501b60d0966a809b13240194035809a005400c82eb10523ecc2a7802b2cd600d465382d5087247f414e940709465caa01ad66b053a08f4b508ca722720a4200ac015043a013200ac0970d1219a4015801500da143401a82eb105620d44fb8791017a28bc24c80eb10164f9c3028ad9135102f6036850d070600ac04b854f15e60724aee406d945600541c1809721520b6441a879105f602fc05e806c817f53bc59340bd812e00541c1802b093228c42018375042e02fc0194015802a28a2036c06d040e0bac41a879110621b544158383047a02f4536833914d502f61c180c900560e4c0778a2f26e63e9c3878f7f081e10ac11381530f76222c05e40ef802a0ce45188b510e1d01b62a7849d00d9005610e8015042a03aa00ac21d006a0bac41a879110661fb431c854f009a025c110860d0c0e06ec11189a915e603bc45c948d206a4754982840d02c200540904223843a0884303804d164d)))) (q (q (ReplayFast.packedGroup 6 0x4460888032836b114c01941b388aa00ca0d8c4ef006506b62268032834f135c571419f9266406cb444121819e00fa08cc121092e04620ced19f02f1048607984e500e10466090811901d6126400586c3267d065e7988e7509663cd20cac19d000d064e27f975c83170cec01f4005800a07b20c4c00515750616002827e81a70014069417d800a0fea0bcc005157d00e6002803882ef0014565416d800a27f20b4c00518dd0596002890682b300146db4155800a25820a9c005162d053e00287b0829700140eb4135800a0ff2098c0052c2504960028b4482430014a5e4119800a280a08bc00517f5043e0028bfe821700145f24109800a314a079c005132503be00289aa81d3001455a40e5800a228a071c005163903360028b28818f001457c40c5800a2eea061c00515a902fe0028b82817b001453340b1800a2a5a03cc005147901de0028a7880eb00145294071800a2a8a036c005141d01ae0028c7480c7255c01f40599d163de42598f7280ab5634019404f888e00ca01ac2450ccd00c640294f0805712642f189c280330e342a28bd929be4fac7ad85a4802f151421a8615047e1a0c333844d023213ec81880152e925bc41de8eea802b185429b86cb055d003e33382332bbe08cc0f09486800b00542988015002e0014019800f215220a47d99674800b006402c84ff09aa005c0028015006a0a9c8ed8afb0db64ee44158833083a103c16a861f044e1f543f6921702a647c41e484b50972110c083906101b6223c3648866803301643eb8034802f00d41538059002e476c415882910661f243ea8fb30fda006401984ff277a444c94a91b715f65b7436d906102b210541ed82271116036a00cc015033e001401a80e90056006411f8d3521da263c29f803100aa0d5c1c4827280630b541404017802a067c01a8017006603a40028215130d005e01a823f0056001400a805909fe005c4c38179215248dc416861f29420f248f84017802a01640a58a8b0192109c57d4005800a38140028605002a0164286800f215200c4003849906be0324305853f002e05dc019403180b2005400790a910523ecc0648d290185003e598835f00ed001602c867125aa003c08f8015006a016416782d124ea21f40158499289e573440d81f720820324002950f00c651340d882e3009d003e338801500b2067c01882cf05a221f451791db105620c441987c910061c4c3f6800f00d6047cae682d100560e4c00a81ab006a08fc00c927500b2138401f881b02da24cc06796892a1e063c20f845d02020cf41a5834103ee194c6a38b31032a06f42c4406ba3b620cc3f688310daa00ac00a805902f201ac064403180b213848eb401580b200540188a9109be01b44c68075146e0a84038407580ea00c40368125006a08fc0d381ad1e725b1203ac0150ce200c40368125131a2a4401a80590cd242a44158829222e3ecc51b823f035a47048fb82d50d6e50e430f803302265f32036c03500da00cc61497550db501b68ed88330fda00540188a9100b213fca0580c88063016400a91db105620cc3e487d50fda0324036898d0c2a01d40198d29041e00c203ac01500da263401a80590a1a24ba036c01523b620ac036803500b219a4b8c8a370056126454e87d7138a00ca036d1db002a20d43c8807514e6032435086a3006a00545bb896b00da2932018c031000d01d601a80c913362dda01ac21500b2143400a80eb00f202c44c68a61153a19c480c882b017a032403a82c7059229cc51b8035255e00cc0ec810f062654f203ac0590a1a03ac03a40bd802a2a4402c8671203220cc3f688310daa00ac0648a2503a6109ca0584c30592532c57d84fd14e628dc55b80330212069c341838d2b1a11340d68c17092a2bfca0940b180b214340758531017e296c51480b1017e016452d91db10661fb44148fb310561f543e48079017a1a8c062805923b620cc3f688310daa067c0d580190056296406484272816532c57d84fd019a298a05fc079017a14c405f86a3059228c40638a2f0192476c41987ed10621b540cf81ab003200ac02c84272816532c57d84fd03ee0336019958d15fe55ca063c05923b620cc3f688291f6620ac3ea87c9018b186410780c3acea00ca05fc0bf0a62016428680eb1c0a475a05fc6710a62067c01580590a1a03ac30c835f16621a3485480c90b9a182c29f8017006502f629880590a1a03ac4c391d912f602c604880b080f3005408f807923b20b2c2988a6080f3016428680eb002a01e4530853123ae28a4048c60b019101e60648059002a01e40488a9d0056067c2988671289e06ac70295730c725faa048c0590a1a03ac048807580ea475a048c05900f2143407580b10c120244a27802a8163577406197b880f3016428680eb002a01e455b81f70ce2609a03cc059002a19cc2df97eb0c12182c0488079153a14c45184091802a2a442988e0480f319cc2df868b10561f5403a805900560d7c0bb83bb006501b617584170161016600a8059043a2abc0cf8531034201b431c80c9146a19c400a8aaf048629c2036c059043a29c400a8aaf0a6228d40cf81a10ce200fc0158689054a292c16d80c9048651340bc8613033e14c4015866900da54d45188a9f148e0b34305944f259e527c0f28e3480db14c48ed882b106a1d443c8806d144e0b34387860b045e) (q (ReplayFast.packedGroup 6 0x3d5c0568007014a3d8a036c06b00560da424c97310936086a015c17f0ac6094c035849b008e06bc0d5818f005501ae24d908301c2126413e849708760554152818302fa3aba02fc07905a203ca027d6b9058900c668f84b31a45007e0ea80d280330c8c25c810500d9005e3368070802b062c52f401194be50fc06240058012184c0024009800a0044ac2800909f6017c086801506be04f478b401580160042004c0112b0a01f4004807109ae001406480e90162109c0684011816e054403b80b70122004400b80bf00f604c403e800900e2135c3368015016d005e03d813100fa0024aa18070802b08fcabb81a117d100460089485016e05441228011000a02dc00a81590a7e080427d814f2ca1005600480710cda01f426b824500220b0416a80b7000a01eca42801502623f5a00ac10f0c1620847d99421025205e2008c245002a40bc0084015821a09141c28004802304340028011005a3f541be4011821a091403e80052a0e05ca004c005047e541ca3695b504fa12641ae81ab00160a22002c01900fa005c00880150012001405b81890c1e19ac03d823f0f02068400f8071087e04c40a88fc703aa46fc16282d502063f5ca8484ff022d007e00c800500221b0c8bf401980f61ab4018807b00221ab400b801f003a00540048005016e0624307866b047e1e04bca8b9d010604c40d08d4302c6040c0a886a700321e4421f830314d90066353883d0f221d5c3ed87ed060607f425d811702160f7428b4017847e005c00280192aee066c79c401980f600440028131002a002405b81890c1e19ac9f191bf05aa540403b4017802200540048005016e062430781790a6a005c0d096c702a217ba00bc005047e48247f9957701ae08247c685692ca100560028011136100260758109009d0016008800509f6185402f810d0012002c21a80150a6e0aecc144009802201ec40d800509f6185402f801700150016008807b1036001401e8499013a00c400480b1093200640384009831205e40588009153601ac21381da803308fc2a286830cce06b421e9551031202bc0d08018815f062411f8011241253c40658201056a040c3e39011252a03a2004c18902f25b1c29a8008813b206c002803d093206240d88071013a068405880af2d8e4b72057c1a10312006600c85b725b902760d8843f047e06243c09209019604ec1008f3902f25b1c29a81f10161001603d8189013a05e4b6385352bca5c6c7f997bd019646fc0d085050009027601f8011103602740d884f9095605ecbb580a3039a58941c684f903621a0c0c4842d1a06060424a813b279a13fcb70816902bd02760088545013a01f402f817b015e0ae415d955102cd02be09c8316813b1aa404e817b0635027640d809d0616579403d8545016e04cc04d820103964054a3585eb015d02763548683007e004440d8189063e02740518149029a044415c9413039a2ba49e68d032ece13fc0b44011893a0042039d09f00e506ee31081788333135ca2a4173804e078c0b3d7350c0100c608881b5040208fc01882c482a30b3403b40dfae6a4a42068c4ff2a06285419e819903dd013e088804f01be13e408881b504022cd4a6740b780f601e203ec11102a1017ea42820102a205ec0a48d45016e01f404c97350a960cc411f82c1058a5d242fb8f392b7e05e40b3803f1c72000402f8583266638c205bc151039a05ec0a38d4502925214100807d0132469cba48d4125220adc6a28147040205440dd80b7007e05cc79c81790c5a43f40b38e390cb60004068857f063106eebc58f8d0d0643f20a8c1b10d5e054410081b5037606ccbf78026837706c4290803282a306c40da820102a2051c6a294d1004e0b1402a81b3038e17e423e959882a306c40dd910b02a106ee0bd81b1036a08040dd9605004e0bc48ae81b30bf2083a0ddcd43108506d60da81bb038d053ea7f8d430aed01ee0df958709ea072408691c10d8a0ae430b8d6d05e201ec3a680a7213e3e34c168685029e003a0e4c329037e561cb9e41bf837e06c4b8889d50d8506fe8fc80e9037e27544d341bf89fe09140df87db10a6470c4f382d50c3e1aea0dfc10323c60f2430b81be83334b3c0bc41738876055410c8f5e82a304440d881c8810b05440058499010905463618fe500ba51a4042c08501d203cc0c58070810b08fc30e84fb010e4abc39e95fb03320214ba681f9086a002c34886c2829f021c27d861d17921cf40cc80270e020042033c14f00ce14fc0a88762829f178c0a74151835e019a0a7c3b100cf4b440a781892d8e054405895870192039408c81e70cd605e417a817302da002c40d807500ce0d2410f4151ad8e053c0bc81890a6a19ac00580c9011e02c403c81510f86087e251807082a31fcc3fa87f71f6620640a894410c825e84079421d807e033c079404d835a013204ec09d063d035669380d519ad086e04a8d7d0a7a05e210ccf6109663a0210bc4fd0099025604a80c88213135426c8108842b007c00d884700923c5a107c687006908361c9842a840f0e4c1bf4007872a001a0ffc39b000d07ee1ce800683ef0e8c00341ed874e001a0f4c39f000d07961d0800683bb0e5c00341d9874a001a0ebc429000d074e2e38006839b12b42854033899600ca0e4c4cd0065071e267803283870f4c01941bb87aa00ca089c1130065) (ReplayFast.packedGroup 6 0x4bdc648920880131284001c0130005001631f80c8800700440c280c900220014005829d002a012c0bc86210cee08f43d1966f00060a9c004800f026a0034020900f05aa3fa49014015800a004411e829d0012003ca6c401180ea032400182a70012003c09a800d0022062433d908f07662134b2d801502f2010417080b3009e5b6430f81d50a8a180c1e4965b0312003c004807900e203cc1f780b0802300540bc80050022002a00ac0c90c420052008c1271c21003e00780dd01ae0044002966b053a002461381a28023003c06b80dd0196000c15380c9000a002c00480111f1a187c31081790d06539c00b86f31f9a180c1e4801904a2199c0d6849d00e2477c0744019adea5eca007c005001659bc008861f019218840bc801729ce00240078204802301d433c8010802f1514b4740158cee0046001800d0012010403c807100ea0b24336906e801f5a8481f4003817a0024001400d800a03ac968805e801300140648041001a02c400780750cf200240c481af0ba2007c9fb817901d216dc3108427102e0b84b6f80bc80130014005800900e2003405883490192017c2138011007e118c0d3819f0f9a1f240d680f30f6e1fa40d8881528160f2410b401180e2003405883490192109c3288179001e01d402f80050016004405e82e1007e1a0c1c680750cf2033c0798b93004206b40d884fd0065004603d821c801f0014b3581af0312068411e829d01921a1c0078cf502f1003600b800d002200140b7800b0cde19dc0bc8545007a59acb3787a32b32253401340118192187400883c9003200340028015006a0b540e280bd05c201d201ac119008205b480740198c3e18840ce4011802200564cd800480230064002801100ba00340b781190386005403a80bd0192010416582e100a5006600680f2802b0a743d181c506ca00d2008c00d002a004407940158c3a00147e080848023003400292d1023201040088a9b018a13fc1658fd10031004600882cb002900460208821033240440828010801b1874002800b255e021c27d800d070100862898b132c5d0036ba483130622003412a8020803f1744033400f8f46025a002c0c900e200140798077000a0464090801f001e00e43368f7d00f100e616a91a70206001408c80410cda04ac01f401f808227bc3c48039059e014417e400580d2017c03b8005016e010c0208071007e00b433680bd04b205c4004c49d01d1001603b80c900120014309965b003e3df416c80bc803f01a402f4009801201a406480bd059a0104aea87890ee2017c40586490c96089400f8fa280d31854021818d0059014e33c804f0376403a021c043000a02f2021c04300ed013e33c8821201e423c30f804f2db1010e03a804300a6017e05884e300e1014e11d82c7054e0bb40928041007e0a9464e880b21ba1d9c0b180290cf24a8472c4043854e0bb409280410086014c09882391779014e163804103ce30040c4965b0cf203241d980d910921d9c3bc81b680870a9c176812501d6010c60082a5062a311c2f28d7d1e95010e09880430191013e0ea855080870b1ca64902703aa18540694033acfa00ca020c0c90082182405840418c0a181c0c48177008206bc29f9427069e33ac72a40418a7e150c0d481df00d900d60da81c70366009a011cce31d8a080c76440219282084a007c07b134e09148fb800f140e008c05c80470041008e007874d03c2269c051963505aa09148fb8617050601ec011827b014e4a4407680350a8a1774b638122804740b44d3400f934e01ec011800f2059008612291f703c2185c7c68285305a03b4034400f848a47dc0f086170172282c02080271f1a0084c168685001d008e4d3824523ee078430b80430046044c03f80de8087078403d8043004211d44874043848a0784b1a827b0c2e003c7c680432e3900f633c8074805757046334003800a017c03c8013005605e401e881b019206ec005808300e203cc001866d009d000e029860b0cee08fc08c801300e203cc03a866d227e463c0de90f3201e20f44db87ff10321f2c16a816104c21f6c20682c1237e040c0ea800301b604743dd87e30f4e024440685850882081a048c40d0cda14cc29a81890c26024424789430342510c2834091816208342a992950385020e009802b007a03243058179103606ec33b800b023201c407280f300ea19b489f90f3201e1ffc0b082e3009e26dc2c3858b081a14ec1328206809f16dcb63916127ee14fc309833d06be068411680b0807b03240158165026205e411f804f0cda00f4305814b02a6031c29f821500421374b2880c2809f004c038403d826205940bc811910421df47d986d5011e01dc321945f0b6e5b1c6178074805708fc015853d21da3c540d6803d047e08540f18f388057052c009965b047e1a0c2a28667035a00ac01f849d009e03a408c80f309fe069401f404f81de038c19d80cc807b08fc027402b8296004cb2d8119005a35f400590b902ca04c4a35877d0c3e1b5432180c88027126c01581890932004c0e980c88027420c009802b0932126c13e800b0bca04c411c803d1e55004e015849b0026125c096407d99b607ec75b406d82360842035ce951f3212cc7cb402b8936126413e803d0932126c0158497240e0554bfb402b8936126413e806b0c320da4015936722560e44036803d1eba))) (q (ReplayFast.packedGroup 6 0xbc029800700da1abc2a285eb2d1900160028061803601aa002c0130002003c017804700a6006c02e92af00e201e405380a100b20de403b85452e22199c0a081b1026e11e40e68061000a005203cc20b028501c60008047049e01e4ae180a700e101e600d81b880ef014c03b833127d64c4a03bd73503625c42034c04900c201a403b81e503ee343a03bcd0d03b23dda034cf691a1207b47b5406187fe0184622806880b3006c3cc4005832e001402c40758206275c088406f809e01bc5184073800200dc1f6407181020ed2005c00b009101be11780c88057013c5238a5b00de5c0a005c00b0055000e0f5800280df002ca9a406d80164262035c00b134d01a60058c1c80cf002c63340638016435a030c00b0115017e005975880bb002c1784057801625e202ac67f0005014e33e800280a3002c539404f801629b2025c00b1301012600582ec808f002c0c14043801608e2020c00b14e100ee0058a74806f1a740014035801628aa017c69b000500660058a54802b00d4021803f0006005401e802f00323432017c00b019600bc0b88a6d034e00f42868037234e0444bab40378016006c01e802f01f6435c001800b000238fc34e80931eee120c0f48f6c805f000c005800104aa032c01e850d01d614643f5871101fe040400b804119463b9c75d869b005e060c8c2811f028204fc74386af1b56055c05a860524ba07d403786ed0dd21c2438b80f1020e064c1844015819614340758057007e005438a8518802b002c01e80a1007e00dc01d80cb003605c453681a721ae00548d34043806a010c022c0090019010600580408087002c00b803d0036435c005850d1c02343401f80f901fa38fc75d847f030603d47ba84ff00a9010600d90d6807b000c00d84a1004100e6005801b217100de0148eba806b000c25080338016000c00d8001000e0084006800f01d62a6c59e8a5f1a1a00fc538869d1eee07a40ec8f6d090638fc07c80fb22a2118a018c00b148100b600780ea804f075c4ab40238052331a00fc01f0046009c01681d900623352016cf8109663a32013c1ed03ca056a011c02303da079468b40239a4607647c2401f81aa3e0c0fb806a8003000c05d80008017280400140018006128400180270042007c0068cfb0026002c7a280011e9207b40fd8f4b1e8e120c2ea838f1c5a60846e7803e8003000c0138013003e00840058f45005a000433e8023001e02ac21d83f9006600d42ea853d18363baa01ac003001e10ec1f183f50026524c84093228067007c6cd8f27030e3b7a016c003207e072c09797468017008400f800d19f6001c005820303ee3d1c7a4848301520112013c021003e003467d80070016008c007801301d6009c7a281f714ea298c5588dc5007d009e00f8021004e3f747a340278042007c0068cfb000e002c011800f03f629d45318ab1058e004c075806280470024010857b03a2000400f8cb71e9a59242bf92231e9647c42ef40218016001c176401f800600665008019003702ec0014019a1ae005e00184a1000d005608882c2802312a4001400f893e000a006c003013200b4005800705da32445a192f700c2028405180130cfe006c08a825b0cca0ed4944800d1aea362c4bd400d811625e487f8ac3019e1bea003c003002a001c008800f047e002c016849f18ce00340c19757002e1a6c0ca801f02ba012400c401f87ee0fd43574019802607ca00bc013000e08fc005802d04ae579402381f2802b000c007849f002a001c008800b001a0f1200ac003093e10ea003c0030022003c11f800b005a319c006803f093e005400380170042006400f80a9121a07a49af40218006005434d9162803f000c11f801f0a96113a00fc01f005a002c4d3401f802a002c01690b9003e09542b495c4803f000c007849f0032458400680110cfe00fc11f802d0016319c904815d29ea026c0538111039a5cd424a8c4501923d6c1e18c8b01110066001867f093608fc8688018802f000c005800f0022126c11f802d18ce003401f849f002a001c33f8017003e346200bc0030016003c008823f005a319c006803f093e005400390b9054e0084011801719d233242c080a905e23374684826305ce05c45254023800600840ff800b001e004424d823f005a319c006803f093e0054003867f003e3452010c0030016003c008849b047e00b4633800d007e127c00a80070cfe344400fd0d10d36458c00cc37122f2589c4234017800619fc11f90d1093e002c016843b09f60fe405482f12f362e72003c0170006001c0f281dd1a361a6c5c0400780063474003869b1702349200bc003067a07640fb82031f22119c07d80a900450056001803f001a08fc016800b18ce126c008800f02d60c6400a976703ba076467f4015800608fc12b867f093643444ef9268802308fc0088175001e002c01690b9006d0046001823f0cfe163a007c003047e1a7412b95e5008e1a4c005802d0022003c00a86670a8e07ca007c0030022175434e823f04ae5794349800f0d2e002c0168d910cce0064357807321310046001869d2bca08fc12b86970022005cc018019808e04ec0c88d40802f000c34e823f04ae1a4c33385630bbd004600885de802b198423490f88023000c11f869d04ae579402386930d2e15ac2b186af0cce119487c400f800600b424d816a801b) (q (ReplayFast.packedGroup 5 0x400d80310006001c0078013019e012c06580eb0082002c0d894ce801708ec27f819301ee397a000c01b002a504c00591a700c6004c0018007019e0324000801b002a504c00591a701ce19b4065801d028a051c04c84d309ea06c427d8f7d087e008423f8ebd09fe0024241807d087600ca010c0cb02e2297c51a8a8f058e070462b8aae803b006c4be897f0cf208ec13587690f16576c007805e8017006c00540158002000c00380cf008a003c00a803d0021005600d82d500c60b6c11f82c112fa292c0b880748003028400080c90046001c3368003003a18fc009801480030004010401d82c6006c00e800f008e017401382db05ee458c5258b031489009e68780f91c85008600180cb00420014064801b00ce002c007800900c618b401a8483039d008e00d80030196029c011802f0142009c04480670016018c79b40278192009c0048094804f004c00281630036293c16d83010f0e3ecca2f8633002b02a400a4023814e00140b180c90006001c00d80cb2412012403183011e6e1e1c3c88fb32842293c531945f058e409c12d861f0c5e01940ea866324b62a4a010c005003600dc9ff825a80232d9407b80fd0045001e00980030196001c0e0801b01922d6c54e80170026181c0278a4705b6012452d8011005a0f2a008c013009e03f40b880291a1e2a6c00881d2800f004c021806f0012004c027801b000e0084006800f00ae33c479b80eb153607b401c4025802613fc0d881630a22053404f8014800700ac0308013019200ac00d80490012003400780eb0076000c031802503a62abc028802714c100960028e031d7e016c012805f1b2256fa01dc0c900360024007803b0092018c01a808f0c5a3dea01ac01301d600d201dc01301d60254031803594c600ec5588027858e009a015c0c90012004c02c801b000e003c0318b5b16ee03ac01580351efa014400c82c9076d00d600980eb006a014c51a40598026032400d80430012001c010800f01d6018c02c903900d2009c51a4069845e32647be4059802603ac0278019006a0b243058ac906f5014e81c97a4807305c49d491d4800302340004037a8020002017c24f000100961288000803f00dc000401d805e0002002c001006e02a402c800f008e001427d81b1026e073400480a1307200748b2801e800b006c002401d878e01ca002c001000a003c0238059005e014c00980692d4600e40e5903f003a00942a482411a66096c35780cb027e181421e80eb00ba029c0648b5b00c600ac6c591dd207200d2034c00100d6004c02c802f00a6151488086af0b5a16c42f4800901420dc4bb680c104a2026c034406b8002) (ReplayFast.packedGroup 2 0x1f007e006c02e8017002600040018007019e006c06580c9009600c400c80630cf208ec00581032826003c07580412a9a06c40d68055002a03dc91784fd092a01341988009072200340028010802b004c07586791cbe09ac3b580090fda075c01285188017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39669 : (runProg 6 (evenMask 217) (s39669,get4 s39669 0) p39669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h72 h76 h84 h90 h94 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1105,(R Z5009 u120 120),Z1105,Z1105⟩,⟨Z1973,Z5653,Z1973,Z1973⟩,⟨(R (R u117 Z2770 117) u125 125),Z7140,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z290,(R (R Z4131 u20 20) u84 84),Z290,Z290⟩,⟨Z1377,(R (R Z5131 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5830,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u121 Z3048 121),(R Z7357 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4683 u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5251,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2409 63),(R Z6843 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3413,(R Z7595 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u72 Z804 72),(R (R Z4908 u20 20) u84 84),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1788,(R Z5491 u120 120),Z1788,Z1788⟩,⟨Z2623,Z6957,Z2623,Z2623⟩,⟨Z3610,Z7803,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z5040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R Z5684 u120 120),Z2035,Z2035⟩,⟨(R u63 Z2830 63),Z7206,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1427,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6577,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u62 Z3191 62),Z7431,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z653,(R (R (R Z4761 u20 20) u76 76) u84 84),Z653,Z653⟩,⟨Z1659,Z5286,Z1659,Z1659⟩,⟨(R u108 Z2486 108),Z6872,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3449,Z7654,Z3449,Z3449⟩⟩,⟨⟨Z864,Z4929,Z864,Z864⟩,⟨Z1830,Z5527,Z1830,Z1830⟩,⟨Z2655,(R Z6996 u28 28),Z2655,Z2655⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5089 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2091 57),(R Z5714 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2899 u64 64),Z7262,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4325,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5190 u20 20) u84 84) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2332,Z6743,Z2332,Z2332⟩,⟨(R u126 Z3306 126),Z7461,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z691,(R (R Z4810 u76 76) u120 120),Z691,Z691⟩,⟨Z1717,Z5426,Z1717,Z1717⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,Z7716,Z3503,Z3503⟩⟩,⟨⟨(R Z940 u20 20),Z4966,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1860,(R Z5563 u120 120),Z1860,Z1860⟩,⟨Z2672,Z7047,Z2672,Z2672⟩,Z3692⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z3999 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1352,(R (R Z5109 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2161,Z5762,Z2161,Z2161⟩,⟨(R u121 Z2961 121),Z7300,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4443,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1566 63),Z5228,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2364 62),Z6788,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3353,(R Z7529 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4853 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1751,Z5449,Z1751,Z1751⟩,⟨Z2586,Z6925,Z2586,Z2586⟩,⟨Z3550,(R Z7760 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u117 Z1058 117),Z4986,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1936,Z5603,Z1936,Z1936⟩,⟨(R Z2716 u84 84),Z7083,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1115,Z5015,Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z5658,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2786 62),Z7150,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4143 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1384,(R (R Z5136 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u107 Z2228 107),(R Z5854 u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3071,Z7367,Z3071,Z3071⟩⟩,⟨⟨Z621,(R Z4743 u76 76),Z621,Z621⟩,⟨Z1639,Z5256,Z1639,Z1639⟩,⟨(R u107 Z2428 107),Z6848,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3425,Z7600,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4913 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1793 107),Z5511,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2637,(R Z6972 u28 28),Z2637,Z2637⟩,⟨Z3615,Z7815,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z1182,(R (R Z5059 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2047,(R Z5690 u120 120),Z2047,Z2047⟩,⟨(R u63 Z2843 63),Z7239,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z4199,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1450,(R (R Z5167 u20 20) u84 84),Z1450,Z1450⟩,⟨(R u108 Z2285 108),Z6715,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3201 126),(R Z7445 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z663,(R (R (R Z4766 u20 20) u76 76) u84 84),Z663,Z663⟩,⟨(R u65 Z1689 65),Z5296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2493 108),Z6883,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3456,(R Z7692 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z897,(R Z4934 u120 120),Z897,Z897⟩,⟨(R Z1839 u44 44),Z5534,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2659,Z7003,Z2659,Z2659⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),(R (R Z5094 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z5727,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2933 57),Z7267,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z436,(R Z4357 u120 120),Z436,Z436⟩,⟨(R u62 Z1509 62),Z5211,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2342 u125 125),Z6756,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3321,Z7472,Z3321,Z3321⟩⟩,⟨⟨(R Z702 u94 94),(R Z4816 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1729,Z5432,Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,(R Z7736 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z958,Z4971,Z958,Z958⟩,⟨Z1871,(R Z5574 u120 120),Z1871,Z1871⟩,⟨Z2680,Z7055,Z2680,Z2680⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4051 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5115 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2166 108),Z5768,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z499,Z4523,Z499,Z499⟩,⟨Z1580,Z5235,Z1580,Z1580⟩,⟨(R u126 Z2377 126),Z6810,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z7537,Z3372,Z3372⟩⟩,⟨⟨Z764,(R (R Z4880 u76 76) u120 120),Z764,Z764⟩,⟨Z1755,Z5456,Z1755,Z1755⟩,⟨Z2598,Z6930,Z2598,Z2598⟩,⟨Z3575,Z7771,Z3575,Z3575⟩⟩,⟨⟨Z1077,Z4992,Z1077,Z1077⟩,⟨Z1949,Z5610,Z1949,Z1949⟩,⟨(R u117 Z2748 117),Z7098,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1127 u94 94),Z5029,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z5665,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2792 62),Z7165,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4151 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1388,(R (R Z5142 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u107 Z2234 107),Z6029,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u108 Z3103 108),Z7381,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z635,(R (R (R Z4751 u20 20) u76 76) u84 84),Z635,Z635⟩,⟨Z1650,Z5262,Z1650,Z1650⟩,⟨Z2463,Z6856,Z2463,Z2463⟩,⟨Z3434,Z7625,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5516,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2643,Z6980,Z2643,Z2643⟩,⟨Z3619,Z7825,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1203 u8 8) u20 20),(R (R Z5063 u20 20) u84 84),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R Z2055 u8 8),Z5696,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2882,(R Z7250 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z389 1),Z4215,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u61 61),(R (R Z5173 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2308,Z6726,Z2308,Z2308⟩,⟨(R u63 Z3230 63),(R Z7450 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z678,(R Z4777 u76 76),Z678,Z678⟩,⟨(R u65 Z1698 65),(R Z5310 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,Z6887,Z2504,Z2504⟩,⟨Z3471,Z7699,Z3471,Z3471⟩⟩,⟨⟨Z909,Z4954,Z909,Z909⟩,⟨Z1848,Z5543,Z1848,Z1848⟩,⟨Z2663,Z7020,Z2663,Z2663⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z1317 90),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5735 u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2941 57),Z7278,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4379,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1520 62),Z5217,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2347 u125 125),Z6764,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3328,Z7492,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),(R Z4830 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5437,Z1735,Z1735⟩,⟨Z2566,Z6912,Z2566,Z2566⟩,⟨Z3528,(R Z7742 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z4976 u120 120),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u117 Z1903 117),Z5591,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2690 u20 20),Z7069,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3715⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4071,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1368,(R (R Z5120 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2180,(R Z5776 u120 120),Z2180,Z2180⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7341,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4541 u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5240,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2386 126),Z6830,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R Z7578 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z777,(R Z4889 u76 76),Z777,Z777⟩,⟨Z1759,Z5465,Z1759,Z1759⟩,⟨(R Z2607 u122 122),Z6934,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3591,Z7781,Z3591,Z3591⟩⟩,⟨⟨Z1088,Z4997,Z1088,Z1088⟩,⟨Z1956,Z5626,Z1956,Z1956⟩,⟨(R u117 Z2755 117),Z7122,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),Z5034,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5670,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),(R Z7192 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R (R Z4163 u20 20) u84 84),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1392,(R (R Z5149 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6497,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3115,Z7396,Z3115,Z3115⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1654 u94 94),Z5269,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6861,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3443,(R Z7645 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z853 65),Z4924,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨Z2647,Z6990,Z2647,Z2647⟩,⟨Z3635,Z7846,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5068 u20 20) u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u72 Z2074 72),Z5709,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2890,(R Z7256 u28 28),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z418 65),(R Z4241 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1485,Z1485⟩,⟨(R Z2319 u61 61),(R Z6738 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7455,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,(R Z4782 u76 76),Z683,Z683⟩,⟨(R u65 Z1704 65),Z5421,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),(R Z6891 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3491,Z7705,Z3491,Z3491⟩⟩,⟨⟨Z928,Z4959,Z928,Z928⟩,⟨(R u108 Z1853 108),(R Z5548 u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2667,(R Z7043 u28 28),Z2667,Z2667⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5104 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2145,Z5741,Z2145,Z2145⟩,⟨(R (R u57 Z2948 57) u61 61),Z7293,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z473,(R Z4411 u120 120),Z473,Z473⟩,⟨(R u63 Z1557 63),Z5223,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2356 62),(R Z6783 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3339,(R Z7512 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),(R Z4841 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5444,Z1743,Z1743⟩,⟨Z2581,Z6920,Z2581,Z2581⟩,⟨Z3545,(R Z7747 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z1046 u53 53),Z4981,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1924,Z5596,Z1924,Z1924⟩,⟨Z2700,Z7075,Z2700,Z2700⟩,Z3738⟩⟩,⟨⟨⟨(R u72 Z286 72),Z4095,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1373,(R (R Z5125 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5820 u120 120),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7350,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z548,Z4623,Z548,Z548⟩,⟨Z1614,Z5245,Z1614,Z1614⟩,⟨(R u126 Z2393 126),Z6837,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R Z7590 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z783 u8 8),(R (R Z4901 u76 76) u120 120),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1763,Z5481,Z1763,Z1763⟩,⟨(R Z2612 u122 122),Z6940,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3596,Z7794,Z3596,Z3596⟩⟩,⟨⟨Z1100,Z5004,Z1100,Z1100⟩,⟨Z1963,(R Z5635 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2764 117),(R Z7135 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨Z1974,Z5655,Z1974,Z1974⟩,⟨(R (R u117 Z2771 117) u125 125),Z7143,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z291,(R (R Z4135 u20 20) u84 84),Z291,Z291⟩,⟨Z1378,(R (R Z5132 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5840 u120 120),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7360 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z599,(R (R (R Z4733 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨(R (R Z1632 u28 28) u64 64),Z5252,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2411 63),(R Z6845 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3415,(R Z7596 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4909 u20 20) u84 84),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1789 u43 43),(R Z5506 u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2632,(R Z6961 u28 28),Z2632,Z2632⟩,⟨Z3611,Z7806,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z5042,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z5685,Z2041,Z2041⟩,⟨(R u63 Z2833 63),Z7213,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R Z4181 u20 20) u84 84),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R u90 Z1433 90),(R (R Z5155 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2279 108),Z6581,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u62 Z3192 62),(R Z7434 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z654,(R (R (R Z4762 u20 20) u76 76) u84 84),Z654,Z654⟩,⟨(R u1 Z1663 1),Z5287,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2487 108),Z6875,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3451,Z7657,Z3451,Z3451⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4930,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1831,(R Z5529 u120 120),Z1831,Z1831⟩,⟨Z2656,(R Z6999 u28 28),Z2656,Z2656⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5090 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2102 57),Z5715,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2900 u64 64),Z7263,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4327,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5208,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2334,Z6746,Z2334,Z2334⟩,⟨(R (R Z3315 u120 120) u127 127),Z7463,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z693,(R Z4813 u76 76),Z693,Z693⟩,⟨Z1723,(R Z5428 u120 120),Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z6896,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,Z7725,Z3505,Z3505⟩⟩,⟨⟨(R Z941 u20 20),Z4967,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1861 108),Z5564,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2674,Z7048,Z2674,Z2674⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4023 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,(R (R Z5110 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2162 u44 44),Z5763,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2962 121),Z7305,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4459 u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1571 63),Z5229,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2365 62),Z6791,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,Z7531,Z3355,Z3355⟩⟩,⟨⟨Z758,(R (R Z4856 u76 76) u120 120),Z758,Z758⟩,⟨Z1752,(R Z5451 u120 120),Z1752,Z1752⟩,⟨Z2590,Z6926,Z2590,Z2590⟩,⟨Z3551,(R Z7761 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4988 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R Z5605 u120 120),Z1937,Z1937⟩,⟨(R (R Z2717 u84 84) u120 120),Z7084,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1121,Z5016,Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5660 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2787 62),Z7156,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4145 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1385,(R (R Z5138 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z5855,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7368,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z625,(R Z4745 u76 76),Z625,Z625⟩,⟨Z1640,Z5258,Z1640,Z1640⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6849,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3427,Z7603,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4914 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z5513,Z1794,Z1794⟩,⟨Z2638,Z6973,Z2638,Z2638⟩,⟨Z3616,Z7818,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R (R Z5060 u20 20) u84 84),Z1184,Z1184⟩,⟨(R Z2052 u8 8),Z5691,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2848 u53 53),Z7246,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),Z4203,(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1461,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1461,Z1461⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6716,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u126 Z3202 126),(R Z7446 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z675,(R Z4771 u76 76),Z675,Z675⟩,⟨(R u65 Z1692 65),(R Z5300 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2497 108),Z6884,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3458,(R Z7695 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u90 Z899 90),Z4935,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1845,Z5535,Z1845,Z1845⟩,⟨Z2660,Z7004,Z2660,Z2660⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1279 121),(R (R Z5095 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z5729 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2937 57),Z7270,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z440,(R Z4359 u120 120),Z440,Z440⟩,⟨(R u62 Z1510 62),Z5212,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2344 u125 125),Z6757,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3323,Z7477,Z3323,Z3323⟩⟩,⟨⟨(R Z703 u94 94),(R Z4818 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1730,Z5433,Z1730,Z1730⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6908,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3521,(R Z7739 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z4972,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1893,Z5587,Z1893,Z1893⟩,⟨Z2683,Z7059,Z2683,Z2683⟩,Z3710⟩⟩,⟨⟨⟨Z247,Z4055,Z247,Z247⟩,⟨(R Z1364 u28 28),(R (R Z5116 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2171,Z5769,Z2171,Z2171⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7334,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z514,Z4525,Z514,Z514⟩,⟨(R (R Z1600 u79 79) u87 87),Z5236,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u126 Z2380 126),Z6813,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z7544,Z3373,Z3373⟩⟩,⟨⟨Z770,(R Z4883 u76 76),Z770,Z770⟩,⟨Z1756,Z5457,Z1756,Z1756⟩,⟨Z2599,Z6931,Z2599,Z2599⟩,⟨Z3578,Z7774,Z3578,Z3578⟩⟩,⟨⟨Z1079,Z4994,Z1079,Z1079⟩,⟨Z1950,Z5611,Z1950,Z1950⟩,⟨(R u117 Z2749 117),Z7106,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1128 u94 94),Z5030,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),Z5666,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7170,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4157 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1389,(R (R Z5143 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u107 Z2235 107),(R Z6309 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u108 Z3105 108),Z7389,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z644,(R (R (R Z4753 u20 20) u76 76) u84 84),Z644,Z644⟩,⟨Z1651,Z5263,Z1651,Z1651⟩,⟨(R (R Z2475 u44 44) u64 64),Z6857,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3437,(R Z7633 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4919 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R Z5518 u120 120),Z1818,Z1818⟩,⟨Z2644,(R Z6982 u28 28),Z2644,Z2644⟩,⟨Z3620,Z7830,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R Z5065 u20 20) u84 84),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2067,(R Z5699 u120 120),Z2067,Z2067⟩,⟨Z2884,(R Z7252 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u61 61),(R (R (R Z5175 u20 20) u84 84) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2310,Z6729,Z2310,Z2310⟩,⟨(R u63 Z3231 63),(R Z7451 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z679,(R Z4778 u76 76),Z679,Z679⟩,⟨(R u65 Z1700 65),Z5418,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6888,Z2507,Z2507⟩,⟨Z3472,Z7700,Z3472,Z3472⟩⟩,⟨⟨(R u90 Z910 90),Z4955,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z1849 108),Z5544,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2664,Z7024,Z2664,Z2664⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z1322 90),(R (R Z5100 u20 20) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 Z2126 121),Z5736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z7281,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z462,Z4383,Z462,Z462⟩,⟨(R Z1521 u26 26),(R Z5219 u120 120),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2348,Z6771,Z2348,Z2348⟩,⟨Z3333,(R Z7502 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z713 7),(R Z4832 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R Z5440 u120 120),Z1739,Z1739⟩,⟨Z2572,Z6915,Z2572,Z2572⟩,⟨Z3531,(R Z7743 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z4977,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u117 Z1905 117),Z5592,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2691 u20 20),(R Z7072 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3733⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4079,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1369,(R (R Z5121 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2187 u122 122),Z5777,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3020 57),(R Z7343 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4543 u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5241,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2388 126),Z6831,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z7579,Z3382,Z3382⟩⟩,⟨⟨(R Z779 u8 8),(R (R Z4891 u76 76) u120 120),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1760,Z5466,Z1760,Z1760⟩,⟨(R Z2608 u122 122),(R Z6936 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3593,Z7785,Z3593,Z3593⟩⟩,⟨⟨Z1090,(R Z4999 u120 120),Z1090,Z1090⟩,⟨Z1957,Z5627,Z1957,Z1957⟩,⟨(R u117 Z2757 117),Z7126,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5680,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z7193,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R (R Z4167 u20 20) u84 84),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1393,(R (R Z5150 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6525,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u108 Z3116 108),Z7409,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1655 u94 94),Z5270,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2481 108),Z6864,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3445,(R Z7647 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z854 65),Z4925,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z5524,Z1824,Z1824⟩,⟨Z2649,(R Z6992 u28 28),Z2649,Z2649⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5710,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2891,Z7257,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z421 65),(R Z4243 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R (R Z5181 u20 20) u84 84),Z1487,Z1487⟩,⟨(R Z2320 u61 61),Z6740,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7456,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z685,(R Z4799 u76 76),Z685,Z685⟩,⟨Z1706,Z5423,Z1706,Z1706⟩,⟨(R u57 Z2521 57),Z6892,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3498,Z7707,Z3498,Z3498⟩⟩,⟨⟨Z932,Z4960,Z932,Z932⟩,⟨Z1854,Z5549,Z1854,Z1854⟩,⟨Z2668,Z7044,Z2668,Z2668⟩,Z3689⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3983 u76 76),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5105 u20 20) u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2157 u44 44),(R Z5744 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2955 121),Z7294,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4427,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1560 63),Z5224,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2358 62),Z6784,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3341,Z7513,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),(R Z4843 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z5446,Z1744,Z1744⟩,⟨Z2582,Z6921,Z2582,Z2582⟩,⟨Z3546,(R Z7749 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z1049 u53 53),Z4983,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1925,Z5598,Z1925,Z1925⟩,⟨Z2706,Z7076,Z2706,Z2706⟩,Z3739⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4111 u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1374,(R (R Z5127 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5821,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u57 Z3033 57),Z7351,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z551,Z4627,Z551,Z551⟩,⟨(R (R Z1628 u28 28) u64 64),Z5247,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z6839 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,(R Z7591 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u72 Z798 72),(R (R Z4904 u20 20) u84 84),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1764,Z5482,Z1764,Z1764⟩,⟨Z2613,Z6944,Z2613,Z2613⟩,⟨Z3602,Z7796,Z3602,Z3602⟩⟩,⟨⟨Z1101,Z5005,Z1101,Z1101⟩,⟨Z1968,Z5636,Z1968,Z1968⟩,⟨(R (R u117 Z2766 117) u125 125),Z7137,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,Z5013,Z1109,Z1109⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨Z2772,Z7146,Z2772,Z2772⟩⟩,⟨⟨Z292,(R (R Z4139 u20 20) u84 84),Z292,Z292⟩,⟨Z1379,(R (R Z5133 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5845,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u121 Z3059 121),Z7364,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,(R Z4734 u76 76),Z609,Z609⟩,⟨Z1637,Z5253,Z1637,Z1637⟩,⟨(R u63 Z2415 63),(R Z6846 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3417,Z7597,Z3417,Z3417⟩⟩,⟨⟨Z811,(R (R Z4910 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1790 u43 43),Z5509,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2634,Z6962,Z2634,Z2634⟩,⟨Z3613,Z7809,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z5044 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z5687,Z2042,Z2042⟩,⟨(R u63 Z2834 63),(R Z7217 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R Z4183 u20 20) u84 84),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5165 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2280 108),Z6681,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3193 62),Z7442,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z656,(R (R (R Z4763 u20 20) u76 76) u84 84),Z656,Z656⟩,⟨(R u1 Z1666 1),(R Z5289 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z6876,Z2488,Z2488⟩,⟨Z3452,Z7665,Z3452,Z3452⟩⟩,⟨⟨(R Z889 u26 26),Z4931,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1834,Z5530,Z1834,Z1834⟩,⟨Z2657,Z7001,Z2657,Z2657⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1274 121),(R (R Z5091 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5725,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z2902 u64 64),Z7265,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4339,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5209,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2336,(R Z6754 u28 28),Z2336,Z2336⟩,⟨Z3318,Z7466,Z3318,Z3318⟩⟩,⟨⟨(R Z699 u94 94),(R Z4814 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1724,Z5429,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6898,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3506,(R Z7733 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z942 u20 20),Z4968,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z1864 108),Z5566,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2677,Z7051,Z2677,Z2677⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4039 u76 76) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1361,(R (R (R Z5112 u20 20) u84 84) u120 120),Z1361,Z1361⟩,⟨(R u108 Z2163 108),(R Z5765 u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u121 Z2963 121),(R Z7322 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4515,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1572 63),(R Z5232 u120 120),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2367 62),Z6804,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3357,Z7532,Z3357,Z3357⟩⟩,⟨⟨Z761,(R Z4876 u76 76),Z761,Z761⟩,⟨Z1753,Z5452,Z1753,Z1753⟩,⟨Z2593,Z6927,Z2593,Z2593⟩,⟨Z3572,(R Z7768 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z4989,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1945,Z5606,Z1945,Z1945⟩,⟨(R (R Z2718 u84 84) u120 120),Z7086,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1124 u94 94),(R Z5018 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z5661,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2789 62),Z7158,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4147 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1386,(R (R Z5140 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u107 Z2232 107),(R Z5860 u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7372,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z631,(R (R Z4748 u76 76) u120 120),Z631,Z631⟩,⟨Z1642,Z5260,Z1642,Z1642⟩,⟨Z2454,Z6851,Z2454,Z2454⟩,⟨Z3428,Z7604,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4915 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1799 107),Z5514,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2640,Z6976,Z2640,Z2640⟩,⟨Z3617,Z7820,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1191,(R (R Z5061 u20 20) u84 84),Z1191,Z1191⟩,⟨(R Z2053 u8 8),Z5693,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R Z7248 u28 28),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z386 72),Z4209,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1469 u61 61),(R (R Z5170 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,Z6723,Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R Z7447 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z676,(R Z4773 u76 76),Z676,Z676⟩,⟨(R u65 Z1694 65),Z5301,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2498 108),Z6885,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3469,Z7697,Z3469,Z3469⟩⟩,⟨⟨(R u90 Z907 90),Z4952,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u108 Z1846 108),Z5537,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2661,Z7006,Z2661,Z2661⟩,Z3663⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨(R u121 Z1280 121),(R (R Z5096 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5732,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2939 57),Z7273,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z444,Z4369,Z444,Z444⟩,⟨(R u62 Z1515 62),Z5214,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2345 u125 125),Z6759,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3324,Z7481,Z3324,Z3324⟩⟩,⟨⟨(R Z704 u94 94),(R Z4821 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1732,Z5435,Z1732,Z1732⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6909,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3522,(R Z7740 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z4973,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z1894 u53 53),Z5588,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2687,Z7061,Z2687,Z2687⟩,Z3712⟩⟩,⟨⟨⟨Z267,Z4063,Z267,Z267⟩,⟨(R Z1365 u28 28),(R (R Z5117 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2173 108),(R Z5771 u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7338,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4527,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5237,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2382 126),Z6816,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,Z7559,Z3375,Z3375⟩⟩,⟨⟨Z771,(R (R Z4886 u76 76) u120 120),Z771,Z771⟩,⟨Z1757,Z5459,Z1757,Z1757⟩,⟨Z2602,Z6932,Z2602,Z2602⟩,⟨Z3579,Z7777,Z3579,Z3579⟩⟩,⟨⟨Z1082,Z4995,Z1082,Z1082⟩,⟨Z1951,(R Z5614 u120 120),Z1951,Z1951⟩,⟨(R u117 Z2751 117),Z7107,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),Z5031,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5667,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7179,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4159 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1390,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1390,Z1390⟩,⟨(R u107 Z2241 107),(R Z6409 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u108 Z3107 108),Z7390,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1652,(R Z5265 u120 120),Z1652,Z1652⟩,⟨(R (R Z2477 u44 44) u64 64),Z6858,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3439,Z7634,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z849 65),Z4922,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z5519,Z1819,Z1819⟩,⟨Z2645,Z6983,Z2645,Z2645⟩,⟨Z3632,Z7834,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1207 u8 8) u20 20),(R (R Z5066 u20 20) u84 84),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R u72 Z2069 72),Z5700,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2885,(R Z7254 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z398 1),Z4227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1473 u61 61),(R (R Z5176 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2316 u61 61),Z6732,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7452 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,(R Z4779 u76 76),Z680,Z680⟩,⟨(R u65 Z1701 65),Z5419,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z6889,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3475,Z7702,Z3475,Z3475⟩⟩,⟨⟨(R Z913 u84 84),Z4956,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1850,Z5545,Z1850,Z1850⟩,⟨Z2665,Z7026,Z2665,Z2665⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3886,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z1328 90),(R (R Z5102 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2128 121),Z5738,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z7285,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4391,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1553,Z5220,Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6774,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3335,Z7503,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4835 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,Z5441,Z1740,Z1740⟩,⟨Z2576,Z6918,Z2576,Z2576⟩,⟨Z3533,(R Z7745 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z1023,Z4979,Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z5593,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,Z7073,Z2694,Z2694⟩,Z3735⟩⟩,⟨⟨⟨(R Z271 u8 8),Z4083,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1370,(R (R Z5122 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5786 u120 120),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u57 Z3022 57),Z7344,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z4567,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6832,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,(R Z7588 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z780 u8 8),(R Z4892 u76 76),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1761,Z5467,Z1761,Z1761⟩,⟨(R Z2610 u122 122),Z6937,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3594,Z7788,Z3594,Z3594⟩⟩,⟨⟨Z1093,Z5000,Z1093,Z1093⟩,⟨Z1961,(R Z5629 u120 120),Z1961,Z1961⟩,⟨(R u117 Z2758 117),(R Z7128 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),Z5037,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5681,Z2030,Z2030⟩,⟨(R u126 Z2818 126),Z7197,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R (R Z4171 u20 20) u84 84),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R u90 Z1421 90),(R (R Z5151 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6533 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u108 Z3117 108),(R Z7413 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1656 u94 94),Z5275,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2482,Z6867,Z2482,Z2482⟩,⟨Z3446,(R Z7650 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),Z4926,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,Z5525,Z1825,Z1825⟩,⟨Z2651,(R Z6993 u28 28),Z2651,Z2651⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5071 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2083,Z5711,Z2083,Z2083⟩,⟨Z2894,Z7258,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z422 65),Z4315,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1490,Z1490⟩,⟨Z2325,Z6741,Z2325,Z2325⟩,⟨(R u126 Z3302 126),Z7458,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z687,(R Z4800 u76 76),Z687,Z687⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6893,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,Z7710,Z3500,Z3500⟩⟩,⟨⟨Z935,Z4961,Z935,Z935⟩,⟨(R u108 Z1858 108),Z5559,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2669,Z7045,Z2669,Z2669⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z3991 u76 76),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5107 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2159 u44 44),(R Z5750 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2956 121),Z7295,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4431,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1562 63),Z5225,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u62 Z2360 62),Z6785,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,Z7520,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4846 u76 76) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5447,Z1746,Z1746⟩,⟨Z2584,(R Z6922 u28 28),Z2584,Z2584⟩,⟨Z3547,(R Z7752 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z1054,Z4984,Z1054,Z1054⟩,⟨Z1928,Z5600,Z1928,Z1928⟩,⟨(R (R Z2714 u84 84) u120 120),Z7077,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z4121 u20 20) u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1375,(R (R Z5128 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5825 u120 120),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u121 Z3046 121),(R Z7354 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,(R Z4639 u120 120),Z557,Z557⟩,⟨(R (R Z1629 u28 28) u64 64),Z5248,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2401,(R Z6840 u28 28),Z2401,Z2401⟩,⟨Z3390,(R Z7592 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u72 Z799 72),(R (R Z4906 u20 20) u84 84),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1765,(R Z5485 u120 120),Z1765,Z1765⟩,⟨Z2619,(R Z6949 u28 28),Z2619,Z2619⟩,⟨Z3603,Z7798,Z3603,Z3603⟩⟩,⟨⟨Z1102,Z5006,Z1102,Z1102⟩,⟨Z1971,(R Z5640 u120 120),Z1971,Z1971⟩,⟨(R (R u117 Z2767 117) u125 125),Z7138,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨Z1976,Z5657,Z1976,Z1976⟩,⟨(R u62 Z2783 62),Z7147,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z293,(R (R Z4141 u20 20) u84 84),Z293,Z293⟩,⟨Z1381,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1381,Z1381⟩,⟨(R u107 Z2226 107),(R Z5850 u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7365,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z620,(R Z4740 u76 76),Z620,Z620⟩,⟨Z1638,(R Z5255 u120 120),Z1638,Z1638⟩,⟨(R Z2423 u43 43),(R Z6847 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3422,Z7598,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4911 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),Z5510,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2635,Z6965,Z2635,Z2635⟩,⟨Z3614,Z7810,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3854,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1149 7),(R (R Z5058 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z5688,Z2044,Z2044⟩,⟨(R u63 Z2842 63),Z7218,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),Z4195,(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1447,(R (R Z5166 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u108 Z2282 108),Z6713,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7444 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z657,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5295 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2491 108),Z6881,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3455,(R Z7688 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u90 Z895 90),Z4932,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1837,Z5532,Z1837,Z1837⟩,⟨Z2658,Z7002,Z2658,Z2658⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),(R (R Z5092 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z5726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2904 u64 64),Z7266,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1504 62),Z5210,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2339,Z6755,Z2339,Z2339⟩,⟨Z3320,Z7469,Z3320,Z3320⟩⟩,⟨⟨(R Z701 u94 94),(R Z4815 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1726,Z5431,Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6899,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,(R Z7734 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z943,Z4969,Z943,Z943⟩,⟨Z1867,(R Z5569 u120 120),Z1867,Z1867⟩,⟨Z2678,Z7054,Z2678,Z2678⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4049 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1362 u28 28),(R (R Z5113 u20 20) u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2164 108),Z5766,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7330,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,Z4521,Z493,Z493⟩,⟨Z1574,Z5233,Z1574,Z1574⟩,⟨(R u62 Z2368 62),(R Z6808 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3359,Z7534,Z3359,Z3359⟩⟩,⟨⟨Z762,(R Z4877 u76 76),Z762,Z762⟩,⟨Z1754,Z5454,Z1754,Z1754⟩,⟨Z2596,Z6929,Z2596,Z2596⟩,⟨Z3574,Z7769,Z3574,Z3574⟩⟩,⟨⟨Z1076,Z4991,Z1076,Z1076⟩,⟨Z1948,Z5609,Z1948,Z1948⟩,⟨(R u117 Z2746 117),(R Z7097 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3821,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1126 u94 94),Z5019,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z5664,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),Z7161,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4149 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1387,(R (R Z5141 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u107 Z2233 107),(R Z5866 u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7375,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z632,(R Z4749 u76 76),Z632,Z632⟩,⟨Z1649,Z5261,Z1649,Z1649⟩,⟨Z2458,Z6854,Z2458,Z2458⟩,⟨Z3430,Z7610,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4916 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),Z5515,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2642,Z6979,Z2642,Z2642⟩,⟨Z3618,Z7821,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1197,(R (R Z5062 u20 20) u84 84),Z1197,Z1197⟩,⟨(R Z2054 u8 8),(R Z5695 u120 120),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2879,(R Z7249 u28 28),Z2879,Z2879⟩⟩,⟨⟨Z387,Z4211,Z387,Z387⟩,⟨(R Z1470 u61 61),(R (R Z5172 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2299,Z6725,Z2299,Z2299⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7448 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z677,(R Z4776 u76 76),Z677,Z677⟩,⟨(R u65 Z1695 65),(R Z5304 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2499 108),Z6886,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3470,Z7698,Z3470,Z3470⟩⟩,⟨⟨(R u90 Z908 90),Z4953,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1847,(R Z5539 u120 120),Z1847,Z1847⟩,⟨Z2662,Z7007,Z2662,Z2662⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z1316 90),(R (R Z5097 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5733,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2940 57),Z7276,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z453,Z4371,Z453,Z453⟩,⟨(R u62 Z1516 62),Z5215,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2346 u125 125),Z6762,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4823 u76 76) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5436,Z1734,Z1734⟩,⟨Z2560,Z6911,Z2560,Z2560⟩,⟨Z3524,(R Z7741 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4974,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1902,Z5590,Z1902,Z1902⟩,⟨(R Z2689 u20 20),Z7068,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3713⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4067,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1366 u28 28),(R (R Z5119 u20 20) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2177 108),Z5772,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3018,Z7340,Z3018,Z3018⟩⟩,⟨⟨(R Z518 u43 43),Z4531,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5239,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2384 126),Z6827,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R Z7568 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z774,(R Z4887 u76 76),Z774,Z774⟩,⟨Z1758,(R Z5461 u120 120),Z1758,Z1758⟩,⟨Z2605,Z6933,Z2605,Z2605⟩,⟨Z3589,Z7780,Z3589,Z3589⟩⟩,⟨⟨Z1087,Z4996,Z1087,Z1087⟩,⟨Z1955,Z5625,Z1955,Z1955⟩,⟨(R u117 Z2752 117),Z7119,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R Z5033 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5669 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7185,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4161 u20 20) u84 84),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1391,(R (R Z5146 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6493 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u108 Z3114 108),Z7391,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1653 u94 94),Z5266,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2478 u64 64),Z6860,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3441,Z7641,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),Z4923,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,Z5521,Z1821,Z1821⟩,⟨Z2646,Z6986,Z2646,Z2646⟩,⟨Z3633,Z7835,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u72 Z1222 72),(R (R Z5067 u20 20) u84 84),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u72 Z2071 72),(R Z5705 u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2888,(R Z7255 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z415 65),Z4231,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1484,(R (R Z5178 u20 20) u84 84),Z1484,Z1484⟩,⟨(R Z2318 u61 61),Z6733,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7454,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z682,(R (R Z4781 u76 76) u120 120),Z682,Z682⟩,⟨(R u65 Z1703 65),Z5420,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z6890,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3489,Z7703,Z3489,Z3489⟩⟩,⟨⟨Z917,Z4958,Z917,Z917⟩,⟨(R u108 Z1852 108),Z5546,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2666,Z7029,Z2666,Z2666⟩,Z3675⟩⟩,⟨⟨⟨Z141,(R Z3975 u76 76),Z141,Z141⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5103 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2136,(R Z5740 u120 120),Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7292,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4399,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1554,Z5222,Z1554,Z1554⟩,⟨(R u62 Z2354 62),Z6777,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,Z7510,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),(R Z4836 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5443,Z1741,Z1741⟩,⟨Z2579,Z6919,Z2579,Z2579⟩,⟨Z3534,(R Z7746 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z1044,Z4980,Z1044,Z1044⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5595 u120 120),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2695,Z7074,Z2695,Z2695⟩,Z3737⟩⟩,⟨⟨⟨(R u72 Z285 72),Z4091,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1372,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5817,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7348,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z547,(R Z4579 u120 120),Z547,Z547⟩,⟨Z1608,(R Z5244 u120 120),Z1608,Z1608⟩,⟨(R u126 Z2391 126),Z6834,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z7589 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z782 u8 8),(R Z4896 u76 76),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1762,(R Z5470 u120 120),Z1762,Z1762⟩,⟨(R Z2611 u122 122),Z6939,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3595,Z7789,Z3595,Z3595⟩⟩,⟨⟨Z1098,Z5002,Z1098,Z1098⟩,⟨Z1962,Z5632,Z1962,Z1962⟩,⟨(R u117 Z2761 117),(R Z7132 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R Z5039 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,Z5682,Z2032,Z2032⟩,⟨Z2825,Z7200,Z2825,Z2825⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R u90 Z1424 90),(R (R Z5152 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6549 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3119 u122 122),Z7421,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z652,(R (R (R Z4760 u20 20) u76 76) u84 84),Z652,Z652⟩,⟨(R Z1658 u94 94),Z5285,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u108 Z2485 108),Z6869,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3447,(R Z7651 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z859,Z4927,Z859,Z859⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨Z2652,(R Z6995 u28 28),Z2652,Z2652⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5088 u20 20) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2089 57),Z5712,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2897,Z7260,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z424 65),Z4319,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5185 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2330,Z6742,Z2330,Z2330⟩,⟨(R u126 Z3303 126),Z7459,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z689,(R Z4801 u76 76),Z689,Z689⟩,⟨Z1715,Z5425,Z1715,Z1715⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6894,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,Z7713,Z3501,Z3501⟩⟩,⟨⟨(R Z938 u20 20),(R Z4963 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1859 108),Z5560,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2671,Z7046,Z2671,Z2671⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z3995 u76 76),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1341,(R (R Z5108 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2160 u44 44),Z5761,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2957 121),Z7298,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4439,Z484,Z484⟩,⟨(R u63 Z1563 63),Z5227,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2362 62),Z6786,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,(R Z7522 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R Z4852 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,Z5448,Z1750,Z1750⟩,⟨Z2585,Z6923,Z2585,Z2585⟩,⟨Z3548,(R Z7754 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u117 Z1056 117),Z4985,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R (R Z2715 u84 84) u120 120),Z7080,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R Z4123 u20 20) u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1376,(R (R Z5130 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5829 u120 120),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7356 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4663 u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1630 u64 64),Z5250,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2404 63),(R Z6841 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3412,(R Z7594 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z800,(R (R Z4907 u20 20) u84 84),Z800,Z800⟩,⟨(R Z1787 u43 43),Z5488,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2620,Z6950,Z2620,Z2620⟩,⟨Z3609,Z7801,Z3609,Z3609⟩⟩,⟨⟨Z1103,Z5007,Z1103,Z1103⟩,⟨Z1972,(R Z5650 u120 120),Z1972,Z1972⟩,⟨(R (R u117 Z2769 117) u125 125),Z7139,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39669 ok39669)
