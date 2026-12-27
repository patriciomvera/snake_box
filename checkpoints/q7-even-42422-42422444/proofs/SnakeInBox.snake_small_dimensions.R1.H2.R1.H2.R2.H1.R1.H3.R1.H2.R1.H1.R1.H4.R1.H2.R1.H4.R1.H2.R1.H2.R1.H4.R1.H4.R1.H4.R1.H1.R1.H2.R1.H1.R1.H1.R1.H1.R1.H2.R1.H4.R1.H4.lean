import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s18848 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 837768490630168628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 8560289124092278980616) (lf 129205167038635) (lf 129205167038635)) (lf 5839167571) (lf 3408215)) (node (node (lf 81605370723245044590002182) (lf 102261292744758) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8855301943827497320592) (lf 8560036930209727168534) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1585320401457315872) (lf 92368037134376)) (node (node (lf 172041) (lf 102263037935674) (lf 172041) (lf 172041)) (node (lf 4362592305) (lf 8191291208715307974694) (lf 4362592305) (lf 4362592305)) (lf 1957999) (lf 128651921178730)) (node (node (lf 11476967587) (lf 5534689829625983565832) (lf 11476967587) (lf 11476967587)) (lf 13758980291) (lf 3383707) (lf 8264979106917989695528))) (node (node (node (lf 7158066364012550996100) (lf 7822284277342989189172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068316684945203691532) (lf 8781316788803793485836) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 48934106488855) (lf 3539301)) (node (node (lf 1187857) (lf 112156897542198) (lf 1187857) (lf 1187857)) (node (lf 4228309031) (lf 8560172038198548529174) (lf 4228309031) (lf 4228309031)) (lf 1013430876934635680) (lf 105557411676171)) (node (node (lf 10478020867438799962124) (lf 1080980466318360660) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624729795) (lf 8560181067388035842110) (lf 13624729795) (lf 13624729795)) (lf 62129856913489) (lf 810733700605444124)) (node (node (lf 810742502202319010) (lf 8191029983444245594120) (lf 810742502202319010) (lf 810742502202319010)) (lf 130305886871693) (lf 3260711) (lf 92365822541864))) (node (node (node (lf 1122439) (lf 954862082821095476) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 8559964871516177481748) (lf 4228243499) (lf 4228243499)) (lf 729173) (lf 3457393)) (node (node (lf 10134659219) (lf 123152013983798) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 7674701306558673305632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 13208364209916567371814) (lf 105562176667712)) (node (node (lf 4228112407) (lf 1080980467258097748) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 8191291226307494019142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1085498367919587536) (lf 954848889621086236)) (node (node (lf 1384489) (lf 7010510420318724866056) (lf 1384489) (lf 1384489)) (lf 7449747535) (lf 3506485) (lf 864785690750533676))) (node (node (node (lf 352267) (lf 8855446060660679245876) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 8781695095570539806740) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15101305037) (lf 3539325)) (node (node (lf 954848892909928580) (lf 864793388808405050) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 7674737337554715590692) (lf 1564735) (lf 1564735)) (lf 13355992209000575549482) (lf 131950455947350)) (node (node (lf 123705863954589) (lf 8456552548) (lf 123705863954589) (lf 123705863954589)) (lf 5973352517) (lf 1908953) (lf 810740298614734888)) (node (node (lf 128104447402121) (lf 7305793433487435923464) (lf 128104447402121) (lf 128104447402121)) (lf 1712209) (lf 3490121) (lf 864785693300752428)))) (node (node (node (node (lf 1335429) (lf 98961818304564) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 6051198665889813790732) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 12544308436063486623764) (lf 3318163)) (node (node (lf 1433745) (lf 918839882200645686) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 7010555464011580047382) (lf 3959857203) (lf 3959857203)) (lf 123710025212065) (lf 94564845453323)) (node (node (lf 729097) (lf 105561572687936) (lf 729097) (lf 729097)) (node (lf 4362477601) (lf 7231979454286396899370) (lf 4362477601) (lf 4362477601)) (lf 69826572574799) (lf 7084306414808068325404)) (node (node (lf 29140078370853) (lf 7231790284410349322248) (lf 29140078370853) (lf 29140078370853)) (lf 15772246211) (lf 3211535) (lf 864783493203755048))) (node (node (node (lf 10000343173) (lf 864790091347263540) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 7969732107153134878732) (lf 97318390243469) (lf 97318390243469)) (lf 12617996333166656897046) (lf 3457383)) (node (node (lf 5436219409) (lf 112158642372662) (lf 5436219409) (lf 5436219409)) (node (lf 3691421737) (lf 8560181045397803286550) (lf 3691421737) (lf 3691421737)) (lf 7181492323) (lf 5771804679)) (node (node (lf 86322065875085) (lf 8634085149367948017748) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778626117) (lf 8781587032269226901566) (lf 6778626117) (lf 6778626117)) (lf 1657386792662138960) (lf 8855247889082935050268)) (node (node (lf 810742502202318980) (lf 7010483398720960593928) (lf 810742502202318980) (lf 810742502202318980)) (lf 130306155323533) (lf 3375405) (lf 1053934678895804456))) (node (node (node (lf 1122313) (lf 8634031088580233429044) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 7305793440084505690132) (lf 11879702695) (lf 11879702695)) (lf 14832722075) (lf 3473779)) (node (node (lf 1220629) (lf 123153758814262) (lf 1220629) (lf 1220629)) (node (lf 104466155389082) (lf 7305793446681575456800) (lf 104466155389082) (lf 104466155389082)) (lf 7047274597) (lf 105559961894923)) (node (node (lf 12819112095) (lf 128649974825046) (lf 12819112095) (lf 12819112095)) (node (lf 13826056326) (lf 8560262136579375169606) (lf 13826056326) (lf 13826056326)) (lf 1085497268139327664) (lf 1008892085283848220)) (node (node (lf 3288670247) (lf 8191102041038283653128) (lf 3288670247) (lf 3288670247)) (lf 7449731143) (lf 3473723) (lf 1008900880973873196))) (node (node (node (lf 1400971) (lf 1080962874132430900) (lf 1400971) (lf 1400971)) (node (lf 97318524526761) (lf 7231844335302459260950) (lf 97318524526761) (lf 97318524526761)) (lf 14832738461) (lf 3441023)) (node (node (lf 5838921751) (lf 8633941019886220738618) (lf 5838921751) (lf 5838921751)) (node (lf 69823216705591) (lf 8560289139485441769508) (lf 69823216705591) (lf 69823216705591)) (lf 131407411765419) (lf 123152148201483)) (node (node (lf 123708011454621) (lf 1080992560946430054) (lf 123708011454621) (lf 123708011454621)) (lf 5973254153) (lf 1007675) (lf 810740300359565352)) (node (node (lf 128104984289417) (lf 7674737322161552801800) (lf 128104984289417) (lf 128104984289417)) (lf 62128917192781) (lf 3440973) (lf 918828888829296684)))) (node (node (node (node (lf 1335431) (lf 1053941275965177908) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 7010429357724455305228) (lf 26941055131685) (lf 26941055131685)) (lf 121510599237781) (lf 3473761)) (node (node (lf 1695883) (lf 105559827677238) (lf 1695883) (lf 1695883)) (node (lf 4094074917) (lf 7453340372176197894166) (lf 4094074917) (lf 4094074917)) (lf 123709890961617) (lf 98962892029963)) (node (node (lf 10671595675) (lf 105561572802624) (lf 10671595675) (lf 10671595675)) (node (lf 12953567392) (lf 7969885249331675054128) (lf 12953567392) (lf 12953567392)) (lf 132507192090831) (lf 774704901438930972)) (node (node (lf 55528357404677) (lf 8559955857719852957704) (lf 55528357404677) (lf 55528357404677)) (lf 44535388872717) (lf 3375389) (lf 8855301938875533361192))) (node (node (node (lf 11074117765) (lf 7822338320538517733428) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907596) (lf 8560181039900245147660) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 53332287348821) (lf 3441003)) (node (node (lf 14026940557) (lf 116555078336566) (lf 14026940557) (lf 14026940557)) (node (lf 450601) (lf 8560226081394077073430) (lf 450601) (lf 450601)) (lf 107598678058756990325784612) (lf 9060515894)) (node (node (lf 990879889489084564) (lf 1053958868151599188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 7969885260326791331908) (lf 117111747289221) (lf 117111747289221)) (lf 132507192107217) (lf 954848888547098652)) (node (node (lf 88859811084653856798556166) (lf 7969714090555602108424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8117504253868195217548) (lf 3178801) (lf 1080956278002286632))) (node (node (node (lf 79174032212100) (lf 98962758090804) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 8560172037099036901396) (lf 12819226795) (lf 12819226795)) (lf 122060556288154) (lf 3187075)) (node (node (lf 5704687637) (lf 8456536118) (lf 5704687637) (lf 5704687637)) (node (lf 4094124077) (lf 8560181050895361425440) (lf 4094124077) (lf 4094124077)) (lf 7584161893) (lf 116557293076564)) (node (node (lf 14966579355) (lf 1053965465221365856) (lf 14966579355) (lf 14966579355)) (node (lf 7047012421) (lf 8560262142076933308496) (lf 7047012421) (lf 7047012421)) (lf 1007667) (lf 7084324435803647606824)) (node (node (lf 2751766537) (lf 7969786148149640167432) (lf 2751766537) (lf 2751766537)) (lf 14966989007) (lf 3350935) (lf 94566456148012))) (node (node (node (lf 81000833945388945089052676) (lf 98964503052340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766697) (lf 8191075027137100775446) (lf 106114751766697) (lf 106114751766697)) (lf 69825498701855) (lf 810733703893778460)) (node (node (lf 10134634630) (lf 954865384040333370) (lf 10134634630) (lf 10134634630)) (node (lf 106115691405487) (lf 7305766428382346068006) (lf 106115691405487) (lf 106115691405487)) (lf 130857655943338) (lf 6845923339)) (node (node (lf 1008911880453079196) (lf 666609718919331852) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7047094281) (lf 69826438225983) (lf 954855485616865320)) (node (node (lf 1044931881915957384) (lf 8781541966586139164680) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 123709085573325) (lf 3178833) (lf 94564845797420)))) (node (node (node (node (lf 1597579) (lf 8264979113515059462196) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 7674512144379207122956) (lf 24741897609229) (lf 24741897609229)) (lf 120960776315028) (lf 3391845)) (node (node (lf 1433759) (lf 105561572507702) (lf 1433759) (lf 1433759)) (node (lf 12148048020) (lf 8781505945485701529622) (lf 12148048020) (lf 12148048020)) (lf 1013431976714764496) (lf 1053941278180196404)) (node (node (lf 6862900449933387776138) (lf 112158642585676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 7674728344649111994430) (lf 5033730115) (lf 5033730115)) (lf 1080995317913600174) (lf 810733698457960476)) (node (node (lf 99517413499043) (lf 7231799291609604079624) (lf 99517413499043) (lf 99517413499043)) (lf 114912724082885) (lf 3195173) (lf 954855485751328808))) (node (node (node (lf 13221798021) (lf 918833286875807796) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 7231799298206673846292) (lf 3288719399) (lf 3288719399)) (lf 6510288983) (lf 3285391)) (node (node (lf 11879587985) (lf 6711590966) (lf 11879587985) (lf 11879587985)) (node (lf 532521) (lf 7010555469509138186272) (lf 532521) (lf 532521)) (lf 61029942616103) (lf 128651921014838)) (node (node (lf 1302559) (lf 1080980466318491732) (lf 1302559) (lf 1302559)) (node (lf 116561454579844) (lf 8560262135479863541828) (lf 116561454579844) (lf 116561454579844)) (lf 132507057856721) (lf 85768752513052)) (node (node (lf 783718705347707014) (lf 7305649318299359805448) (lf 783718705347707014) (lf 783718705347707014)) (lf 8707854109071898083468) (lf 3375413) (lf 810742497772208172))) (node (node (node (lf 92368641532036) (lf 98964502921268) (lf 92368641532036) (lf 92368641532036)) (node (lf 16040583343) (lf 7969930269934786052116) (lf 16040583343) (lf 16040583343)) (lf 1810645) (lf 3416479)) (node (node (lf 99516339626117) (lf 1080992560946430006) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 7969759141945038684196) (lf 4362575901) (lf 4362575901)) (lf 13282160193960349040680) (lf 123154362794070)) (node (node (lf 1318945) (lf 1080987063388258400) (lf 1318945) (lf 1318945)) (lf 5436399625) (lf 13651140117477859147826) (lf 7527082322370501181480)) (node (node (lf 7046766601) (lf 7674701293364533772296) (lf 7046766601) (lf 7046766601)) (lf 16040714443) (lf 3547567) (lf 8633913990591875072044))) (node (node (node (lf 6346382602072256233604) (lf 864793387331960886) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607913) (lf 7674584207470803320854) (lf 132504104607913) (lf 132504104607913)) (lf 123160269275294) (lf 810740300963545128)) (node (node (lf 270359) (lf 102261427306554) (lf 270359) (lf 270359)) (node (lf 105565935485086) (lf 7969876236634862157862) (lf 105565935485086) (lf 105565935485086)) (lf 16175177933) (lf 128649974824971)) (node (node (lf 2617548835) (lf 972881980969123902) (lf 2617548835) (lf 2617548835)) (lf 12101532535098593280008) (lf 3195139) (lf 92365822279720)) (node (node (lf 90067113590792198824411146) (lf 8560226073697495678984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1008921229322190992) (lf 3473749) (lf 1080958476085919788))))) (node (node (node (node (node (lf 1106053) (lf 864790088797044788) (lf 1106053) (lf 1106053)) (node (lf 129205167022243) (lf 5534689831825006821388) (lf 129205167022243) (lf 129205167022243)) (lf 1744981) (lf 3424599)) (node (node (lf 1187979) (lf 102261426962486) (lf 1187979) (lf 1187979)) (node (lf 8855301943827497287824) (lf 6494019608349008805910) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12986944728738332016672) (lf 1008898684568207400)) (node (node (lf 729109) (lf 1053944575842664506) (lf 729109) (lf 729109)) (node (lf 4362592289) (lf 8191327237512327004198) (lf 4362592289) (lf 4362592289)) (lf 62129856929895) (lf 131950456062064)) (node (node (lf 11476983971) (lf 5903624711100845686792) (lf 11476983971) (lf 11476983971)) (lf 129206375243971) (lf 3195149) (lf 837761896513224744))) (node (node (node (lf 1089541) (lf 864790090273521716) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 6051207673089068548108) (lf 97318390292645) (lf 97318390292645)) (lf 52232641470535) (lf 3359079)) (node (node (lf 3288473613) (lf 112157031759926) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 7674737329858134196246) (lf 4228309015) (lf 4228309015)) (lf 6913040483) (lf 105562444922934)) (node (node (lf 10478020865789331144716) (lf 116556688965716) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 111063963566275) (lf 8781541996272953114686) (lf 111063963566275) (lf 111063963566275)) (lf 62129856913457) (lf 810733701544968220)) (node (node (lf 774711505958748292) (lf 8559964864919107715080) (lf 774711505958748292) (lf 774711505958748292)) (lf 121510062301381) (lf 3309863) (lf 1008898682353614888))) (node (node (node (lf 1237127) (lf 8265096207105371308084) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 7010483405318030360596) (lf 4228243495) (lf 4228243495)) (lf 794713) (lf 3482023)) (node (node (lf 10403094675) (lf 123152148201526) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 7969849211738563002400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13208337187768711561254) (lf 1008911876090232839)) (node (node (lf 6375858207) (lf 123152148201558) (lf 6375858207) (lf 6375858207)) (node (lf 113263053914246) (lf 8560226107782356140102) (lf 113263053914246) (lf 113263053914246)) (lf 1085498367919587504) (lf 954848889755303964)) (node (node (lf 26940786663461) (lf 7231871349203642138632) (lf 26940786663461) (lf 26940786663461)) (lf 6375989323) (lf 3522869) (lf 918828887084285996))) (node (node (node (lf 614411) (lf 1008905281033994292) (lf 614411) (lf 614411)) (node (lf 91882494649641645491191848) (lf 7969687076654419230742) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 15101304989) (lf 3359103)) (node (node (lf 954862087519248530) (lf 8265006138411358617658) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738356244535) (lf 7969885242734605287460) (lf 35738356244535) (lf 35738356244535)) (lf 13355992209000575352874) (lf 9060728918)) (node (node (lf 123708011454623) (lf 1080992560946430052) (lf 123708011454623) (lf 123708011454623)) (lf 7047094341) (lf 1900760) (lf 810740298748952616)) (node (node (lf 97318121808009) (lf 7674728314962298044424) (lf 97318121808009) (lf 97318121808009)) (lf 7583965263) (lf 3162443) (lf 8633941012189639344172)))) (node (node (node (node (lf 1597573) (lf 1008905279020384308) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 6124985642184786214924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 102762974708232082422267924) (lf 3375457)) (node (node (lf 1695889) (lf 954868679756480566) (lf 1695889) (lf 1695889)) (node (lf 3557187619) (lf 7969786155846221561878) (lf 3557187619) (lf 3557187619)) (lf 123710025179345) (lf 98965106638900)) (node (node (lf 1269787) (lf 105559962189888) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779502624) (lf 7969849217236121141290) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 69826572574767) (lf 7822176177757792567324)) (node (node (lf 55528357437477) (lf 7305577260705321746440) (lf 55528357437477) (lf 55528357437477)) (lf 8634004080183119200394) (lf 3244303) (lf 8265006128515753967656))) (node (node (node (lf 11074084997) (lf 8633941016587685855284) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 7969759128750899150860) (lf 130304007577765) (lf 130304007577765)) (lf 12617969311018801217558) (lf 3342697)) (node (node (lf 9731940489) (lf 116554004594742) (lf 9731940489) (lf 9731940489)) (node (lf 450613) (lf 8781541974282720559126) (lf 450613) (lf 450613)) (lf 57731139018789) (lf 9060401206)) (node (node (lf 88521223348365) (lf 8855446078252865290324) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778691653) (lf 8781623061066245931070) (lf 6778691653) (lf 6778691653)) (lf 1657386792662138928) (lf 810733703289798684)) (node (node (lf 1368103) (lf 7231844327605877866504) (lf 1368103) (lf 1368103)) (lf 121509793800333) (lf 3440941) (lf 1080956277062680616))) (node (node (node (lf 335881) (lf 8855392017465150701620) (lf 335881) (lf 335881)) (node (lf 12819243183) (lf 7674728321559367811092) (lf 12819243183) (lf 12819243183)) (lf 14966939803) (lf 3506547)) (node (node (lf 5704425491) (lf 6845923382) (lf 5704425491) (lf 5704425491)) (node (lf 12550750362) (lf 8560172043696106668064) (lf 12550750362) (lf 12550750362)) (lf 57731273498665) (lf 1080969471201902599)) (node (node (lf 14966595743) (lf 131948912361558) (lf 14966595743) (lf 14966595743)) (node (lf 113263053914246) (lf 8781623065464292442182) (lf 113263053914246) (lf 113263053914246)) (lf 958547) (lf 85770363519004)) (node (node (lf 2751782921) (lf 8560036922513145774088) (lf 2751782921) (lf 2751782921)) (lf 7449862223) (lf 3244351) (lf 94564711317548))) (node (node (node (lf 1663115) (lf 98964503035956) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 7305631311597431685142) (lf 132503030849709) (lf 132503030849709)) (lf 1826911) (lf 3473791)) (node (node (lf 84023517546408279781031942) (lf 8855301948771138011194) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705583) (lf 7969786164642314584102) (lf 69823216705583) (lf 69823216705583)) (lf 130857723322570) (lf 1080987064931844192)) (node (node (lf 123708011454609) (lf 128651317035110) (lf 123708011454609) (lf 123708011454609)) (lf 7046995977) (lf 208915397509180) (lf 837761893560401960)) (node (node (lf 792726454291169416) (lf 7969885227341442498568) (lf 792726454291169416) (lf 792726454291169416)) (lf 7584096337) (lf 3457357) (lf 954857684774584364)))) (node (node (node (node (lf 1597575) (lf 1080962874132054068) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 7231790286609372577804) (lf 33538393350187) (lf 33538393350187)) (lf 119311307415701) (lf 3490145)) (node (node (lf 1302663) (lf 105559961894966) (lf 1302663) (lf 1302663)) (node (lf 93091568025196665124454420) (lf 7674701301061115166742) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 123709890961569) (lf 1053941275965161479)) (node (node (lf 10537361555) (lf 1080969471202213952) (lf 10537361555) (lf 10537361555)) (node (lf 12953452704) (lf 8560181059691454447664) (lf 12953452704) (lf 12953452704)) (lf 132507192090799) (lf 6862963500321660567580)) (node (node (lf 88253503491431971867082756) (lf 5903633718300100444168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12248998395249496195084) (lf 3440925) (lf 864783495888109608))) (node (node (node (lf 13221601413) (lf 918833285802065972) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 7969903243938975268876) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 5973401685) (lf 3457387)) (node (node (lf 10805715081) (lf 1080980466318344246) (lf 10805715081) (lf 10805715081)) (node (lf 4362510377) (lf 8781695096670051434518) (lf 4362510377) (lf 4362510377)) (lf 13134604253569890156580) (lf 6845546503)) (node (node (lf 990879889489084556) (lf 1080980466318475348) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 116561924366530) (lf 8560181070686570725444) (lf 116561924366530) (lf 116561924366530)) (lf 132507192074449) (lf 85767678771228)) (node (node (lf 88859811120682653817520134) (lf 8560009900915381501960) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8707800064226900869260) (lf 3211569) (lf 810742494550982700))) (node (node (node (lf 756683911430455428) (lf 98962892308532) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040452267) (lf 7674737328758622568468) (lf 16040452267) (lf 16040452267)) (lf 14765605018) (lf 3219847)) (node (node (lf 46732801187861) (lf 128649974825014) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 8560226086891635212320) (lf 4094124061) (lf 4094124061)) (lf 62129454227497) (lf 116555078336523)) (node (node (lf 12819095703) (lf 1080987063388242016) (lf 12819095703) (lf 12819095703)) (node (lf 4765294601) (lf 8781650092559614853200) (lf 4765294601) (lf 4765294601)) (lf 811091) (lf 774711501729923112)) (node (node (lf 7046766629) (lf 8560081958509419560968) (lf 7046766629) (lf 7046766629)) (lf 16040730831) (lf 3375425) (lf 7084387488397454164012))) (node (node (node (lf 81000834017446539126980612) (lf 8855491096656953032756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833321) (lf 8560009908611962896406) (lf 132503030833321) (lf 132503030833321)) (lf 69825364418591) (lf 810733704162213916)) (node (node (lf 10604437638) (lf 102261427191866) (lf 10604437638) (lf 10604437638)) (node (lf 106115691405471) (lf 7969849215037097885734) (lf 106115691405471) (lf 106115691405471)) (lf 16175177963) (lf 128651921014884)) (node (node (lf 8265006124671624773776) (lf 936836691678330912) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7047159817) (lf 1720444884832075870) (lf 92364748537896)) (node (node (lf 1044931881915941000) (lf 7969903241739952013320) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 132506252353741) (lf 3375445) (lf 1008900881242652716)))) (node (node (node (node (lf 1335443) (lf 837768493582991412) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 7969660049559096819724) (lf 33538393350181) (lf 33538393350181)) (lf 118761551593620) (lf 3424613)) (node (node (lf 1695903) (lf 954875276826345526) (lf 1695903) (lf 1695903)) (node (lf 12148048020) (lf 7305793441184017317910) (lf 12148048020) (lf 12148048020)) (lf 1013431976714764448) (lf 98965107228724)) (node (node (lf 1286173) (lf 1008922871206690900) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 8560172060188781084734) (lf 5033746499) (lf 5033746499)) (lf 131957436039342) (lf 6862999529118679597084)) (node (node (lf 99517413531813) (lf 7305586267904576503816) (lf 99517413531813) (lf 99517413531813)) (lf 130306155323595) (lf 3227941) (lf 8265096200508301541416))) (node (node (node (lf 188423) (lf 8633995059783214399540) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 7305586274501646270484) (lf 4228259887) (lf 4228259887)) (lf 729175) (lf 3375473)) (node (node (lf 14027071633) (lf 6845808694) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 7969786161343779700768) (lf 1531963) (lf 1531963)) (lf 57731273252903) (lf 131950455947318)) (node (node (lf 4228128799) (lf 116556689096788) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 8781695121958818873412) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507057856689) (lf 1080949679992520732)) (node (node (lf 92370185240710) (lf 7674584199774221926408) (lf 92370185240710) (lf 92370185240710)) (lf 5436465227) (lf 3391797) (lf 8633886968994110799916))) (node (node (node (lf 1138699) (lf 1008905279289163828) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 8560226080294565445652) (lf 1450033) (lf 1450033)) (lf 1810637) (lf 3441021)) (node (node (lf 117110136348821) (lf 128651317035062) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 7969786163542802956324) (lf 4094074925) (lf 4094074925)) (lf 16175145129) (lf 9060515926)) (node (node (lf 4362346525) (lf 123153758863456) (lf 4362346525) (lf 4362346525)) (lf 7047159879) (lf 958565) (lf 7822230227550390878248)) (node (node (lf 92919941079177) (lf 7969849198544423469064) (lf 92919941079177) (lf 92919941079177)) (lf 14966972615) (lf 3293511) (lf 8855274919476792344620))) (node (node (node (lf 7526974222789667537028) (lf 954865381221548086) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7084346957107568115856) (lf 7231871356900223533078) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1843297) (lf 92368036872232)) (node (node (lf 188425) (lf 1080966172667314234) (lf 188425) (lf 188425)) (node (lf 105015844126878) (lf 7969885243834116915238) (lf 105015844126878) (lf 105015844126878)) (lf 16175177901) (lf 131948912361483)) (node (node (lf 2885984291) (lf 972881981371777086) (lf 2885984291) (lf 2885984291)) (lf 12175202411205714526218) (lf 3318163) (lf 1080956277062287400)) (node (node (lf 90068884478223274941366282) (lf 8191327221019652587528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1080978823360118928) (lf 3490133) (lf 1053936877919060012))))) (node (node (node (node (node (lf 1138821) (lf 918833285130797108) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 5682263784414951669772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 46734814781461) (lf 3473751)) (node (node (lf 1187975) (lf 1080966172666970166) (lf 1187975) (lf 1187975)) (node (lf 8855301943827363070096) (lf 7010528442413815775254) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1585320401054597152) (lf 92368037249064)) (node (node (lf 270345) (lf 8265096213702441074752) (lf 270345) (lf 270345)) (node (lf 35738356162593) (lf 8560289140584953397286) (lf 35738356162593) (lf 35738356162593)) (lf 69826572574827) (lf 6641584557038233780252)) (node (node (lf 1351717) (lf 6124985639985762959368) (lf 1351717) (lf 1351717)) (lf 15772262603) (lf 3244301) (lf 837761898123837480))) (node (node (node (lf 2483134469) (lf 8265006135112823734324) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 6272568601973985820684) (lf 130304007577771) (lf 130304007577771)) (lf 52232641372183) (lf 3408231)) (node (node (lf 5435957261) (lf 1053954470104891446) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 7969885235038023893014) (lf 3691307031) (lf 3691307031)) (lf 7181475939) (lf 112159246352438)) (node (node (lf 10478020867438799912972) (lf 1008922871475208276) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1613893) (lf 7969930293024530235454) (lf 1613893) (lf 1613893)) (lf 62129856716849) (lf 810733701679185948)) (node (node (lf 810740302977712260) (lf 8781325793804024987656) (lf 810740302977712260) (lf 810740302977712260)) (lf 130306155323589) (lf 3326247) (lf 92365822656552))) (node (node (node (lf 1368199) (lf 954862083760619572) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 7969732111551181389844) (lf 7449468967) (lf 7449468967)) (lf 15101272277) (lf 3506545)) (node (node (lf 10403111059) (lf 1053965465221333046) (lf 10403111059) (lf 10403111059)) (node (lf 12752216234) (lf 8560145022098342395936) (lf 12752216234) (lf 12752216234)) (lf 1908841) (lf 1008911878707740736)) (node (node (lf 10805829787) (lf 6845923414) (lf 10805829787) (lf 10805829787)) (node (lf 113263053914246) (lf 8781587036667273412678) (lf 113263053914246) (lf 113263053914246)) (lf 1085498367919390896) (lf 954848891365916700)) (node (node (lf 2751782949) (lf 7305658325498614562824) (lf 2751782949) (lf 2751782949)) (lf 7449731147) (lf 3359035) (lf 954857684640120876))) (node (node (node (lf 1155211) (lf 98962892423220) (lf 1155211) (lf 1155211)) (node (lf 91882494582086001678942224) (lf 6125039690877872898070) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832804045) (lf 3383707)) (node (node (lf 954862087049461892) (lf 864793389747929146) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 8560181053094384680996) (lf 69823350956091) (lf 69823350956091)) (lf 13355992207350703931434) (lf 123154362826848)) (node (node (lf 106113677893777) (lf 128651317035108) (lf 106113677893777) (lf 106113677893777)) (lf 5436383241) (lf 1040507) (lf 8633886966795087544360)) (node (node (lf 128104984289445) (lf 7969876220142187741192) (lf 128104984289445) (lf 128104984289445)) (lf 6510223437) (lf 3195211) (lf 8855301941074556616748)))) (node (node (node (node (lf 1138823) (lf 98962757828660) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 6272559594774731063308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12544308434414017740820) (lf 3408225)) (node (node (lf 1302667) (lf 105558888153142) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 7231979443291280621590) (lf 3959873587) (lf 3959873587)) (lf 123710025179297) (lf 954862086109429812)) (node (node (lf 87421711769747) (lf 1053947873035321408) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115624206496) (lf 8781505956480817807402) (lf 106115624206496) (lf 106115624206496)) (lf 69826438324327) (lf 8264898035527627112476)) (node (node (lf 55528894308389) (lf 7674512142180183867400) (lf 55528894308389) (lf 55528894308389)) (lf 1679437) (lf 3293455) (lf 864783494143279144))) (node (node (node (lf 13221568645) (lf 8855301945472603127860) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 7969786150348663422988) (lf 130304007577741) (lf 130304007577741)) (lf 12617996333166656798742) (lf 3359083)) (node (node (lf 10805715085) (lf 1008922871206674486) (lf 10805715085) (lf 10805715085)) (node (lf 4362526761) (lf 7969930271034297679894) (lf 4362526761) (lf 4362526761)) (lf 13134604255219359170628) (lf 5771804683)) (node (node (lf 121506840682645) (lf 1008922873220038740) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 8781695118660283990078) (lf 55531042086981) (lf 55531042086981)) (lf 1657386792661942320) (lf 864776894657511452)) (node (node (lf 56628540153895) (lf 7305631303900850290696) (lf 56628540153895) (lf 56628540153895)) (lf 130305886822541) (lf 3457325) (lf 92367433285672))) (node (node (node (lf 92918464454789) (lf 954862085505450036) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040468655) (lf 7969876226739257507860) (lf 16040468655) (lf 16040468655)) (lf 14899970250) (lf 3252619)) (node (node (lf 3557007381) (lf 128649974808630) (lf 3557007381) (lf 3557007381)) (node (lf 4362575931) (lf 7674737335355692335136) (lf 4362575931) (lf 4362575931)) (lf 7584161895) (lf 112157031759883)) (node (node (lf 10671579287) (lf 8456552534) (lf 10671579287) (lf 10671579287)) (node (lf 5436399685) (lf 8560289158177139441734) (lf 5436399685) (lf 5436399685)) (lf 1007715) (lf 6641602578033813061672)) (node (node (lf 7046766631) (lf 8781397851398063046664) (lf 7046766631) (lf 7046766631)) (lf 14027448523) (lf 3277119) (lf 94564845535276))) (node (node (node (lf 1155085) (lf 1053941275965571124) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 7674566193072293806102) (lf 106114751783081) (lf 106114751783081)) (lf 69825498701911) (lf 3506559)) (node (node (lf 86871553228934) (lf 8265096210403906191418) (lf 86871553228934) (lf 86871553228934)) (node (lf 96111964126363120197550110) (lf 8191147093527231856678) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 130857723322538) (lf 123154363039840)) (node (node (lf 864779649745649808) (lf 131949851967590) (lf 864779649745649808) (lf 864779649745649808)) (lf 7047159889) (lf 1941725) (lf 864783491727278120)) (node (node (lf 1044931881915957412) (lf 8191246156226359771144) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 7583965201) (lf 3490125) (lf 8265096202707324796972)))) (node (node (node (node (lf 1204363) (lf 98964502659124) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 7305577262904345001996) (lf 26941055131661) (lf 26941055131661)) (lf 121510330671253) (lf 3514795)) (node (node (lf 1433735) (lf 1053947873035026486) (lf 1433735) (lf 1433735)) (node (lf 1482916) (lf 7969849206241004863510) (lf 1482916) (lf 1482916)) (lf 123709890896033) (lf 1053941277911760948)) (node (node (lf 12550643867) (lf 105561572819008) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 7969930285327948841008) (lf 1597507) (lf 1597507)) (lf 131957436268750) (lf 774704903586414620)) (node (node (lf 88255274378863047984037892) (lf 6124994647185017716744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1495239061920104460) (lf 3490077) (lf 7822338313941447966760))) (node (node (node (lf 11074183301) (lf 8265060178308352278580) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 5903633724897170210836) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5973401685) (lf 3506539)) (node (node (lf 11879456905) (lf 116556688949302) (lf 11879456905) (lf 11879456905)) (node (lf 532533) (lf 7969741125347505913888) (lf 532533) (lf 532533)) (lf 13134604255219358924836) (lf 9060532278)) (node (node (lf 990878240020267148) (lf 116556689080404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954875284410613892) (lf 7969930296323065118788) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507192074417) (lf 1008892084880850972)) (node (node (lf 88859811120685952419553286) (lf 6125057697579801018376) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 8707854109071898132620) (lf 3244337) (lf 6862999537914772619308))) (node (node (node (lf 92368171745412) (lf 1053941275965440052) (lf 92368171745412) (lf 92368171745412)) (node (lf 12819226791) (lf 7969885233938512265236) (lf 12819226791) (lf 12819226791)) (lf 14899822746) (lf 3375485)) (node (node (lf 99516339626131) (lf 131948912361526) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575925) (lf 8781695102167609573408) (lf 4362575925) (lf 4362575925)) (lf 7047258153) (lf 1080980467862077524)) (node (node (lf 14966579351) (lf 123153758847072) (lf 14966579351) (lf 14966579351)) (node (lf 5973352519) (lf 8781695136252470034526) (lf 5973352519) (lf 5973352519)) (lf 811059) (lf 810740295527727144)) (node (node (lf 3288670217) (lf 7231979435594699227144) (lf 3288670217) (lf 3288670217)) (lf 13893198023) (lf 3408193) (lf 837764095402262572))) (node (node (node (lf 112710479126669) (lf 1053941277307781172) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607917) (lf 6272631657866327261206) (lf 132504104607917) (lf 132504104607917)) (lf 15101321423) (lf 954848891969896476)) (node (node (lf 2214780949) (lf 102263037804602) (lf 2214780949) (lf 2214780949)) (node (lf 105565935583406) (lf 8560145025396877279270) (lf 105565935583406) (lf 105565935583406)) (lf 15906726093) (lf 131950455947364)) (node (node (lf 1008911880453079184) (lf 855777395541000234) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 12101532535098593296452) (lf 1720444884832075838) (lf 1008898681950617640)) (node (node (lf 1400875) (lf 7969930263337716285448) (lf 1400875) (lf 1400875)) (lf 132506252353681) (lf 3391829) (lf 1008900881376870444)))) (node (node (node (node (lf 1597587) (lf 8633913994989921583156) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 8191020978444014092300) (lf 26941055082509) (lf 26941055082509)) (lf 120960574849172) (lf 3457381)) (node (node (lf 1695919) (lf 112155958018102) (lf 1695919) (lf 1695919)) (node (lf 4228309043) (lf 7674728322658879438870) (lf 4228309043) (lf 4228309043)) (lf 1013431976714698912) (lf 105557411676167)) (node (node (lf 10477894764999764770828) (lf 116554944135252) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 7674737351848366751806) (lf 13356277955) (lf 13356277955)) (lf 131407344681134) (lf 7084360458003596869660)) (node (node (lf 99517145063557) (lf 7674521149379438624776) (lf 99517145063557) (lf 99517145063557)) (lf 121509793849541) (lf 3211559) (lf 954855486690852904))) (node (node (node (lf 319495) (lf 8855355988668131672116) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 7674521155976508391444) (lf 7449485359) (lf 7449485359)) (lf 6510288981) (lf 3408241)) (node (node (lf 14027202705) (lf 131948912230454) (lf 14027202705) (lf 14027202705)) (node (lf 34638710399019) (lf 7305766425083811184672) (lf 34638710399019) (lf 34638710399019)) (lf 61029808136231) (lf 9060728886)) (node (node (lf 2080595991) (lf 8855491114249139077204) (lf 2080595991) (lf 2080595991)) (node (lf 116561924366468) (lf 8781560015069509140550) (lf 116561924366468) (lf 116561924366468)) (lf 132507057660081) (lf 85770363125788)) (node (node (lf 95668787273862) (lf 7969732104954111623176) (lf 95668787273862) (lf 95668787273862)) (lf 5436465223) (lf 3424565) (lf 810742499382820908))) (node (node (node (lf 106507) (lf 1008905279423381556) (lf 106507) (lf 106507)) (node (lf 62125695672361) (lf 8191327227616722354196) (lf 62125695672361) (lf 62125695672361)) (lf 1810589) (lf 3473789)) (node (node (lf 117110136283269) (lf 131949851967542) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 7969849213937586257956) (lf 4094074909) (lf 4094074909)) (lf 16108036264) (lf 9060532310)) (node (node (lf 6509830173) (lf 128649974825060) (lf 6509830173) (lf 6509830173)) (lf 5973270537) (lf 958549) (lf 810740297675210792)) (node (node (lf 128104447402149) (lf 8560145008904202862600) (lf 128104447402149) (lf 128104447402149)) (lf 16040714439) (lf 3408201) (lf 837764097147093036))) (node (node (node (lf 7527046280383705464964) (lf 102260353220662) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8855301943827497320616) (lf 7305658333195195957270) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 53332689952801) (lf 918826692020633640)) (node (node (lf 729111) (lf 102263037919290) (lf 729111) (lf 729111)) (node (lf 1581121) (lf 8191246172719034187814) (lf 1581121) (lf 1581121)) (lf 15906480301) (lf 9060728934)) (node (node (lf 2886000675) (lf 5460866824533992112136) (lf 2886000675) (lf 2886000675)) (lf 13893214411) (lf 3416479) (lf 92367432892456)) (node (node (lf 90068884532267569981440010) (lf 8560262102494514708488) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1080987069898670224) (lf 3539285) (lf 1080958476085936172))))) (node (node (node (node (node (lf 1204357) (lf 954862082686631988) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 5903624713299868942348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12544308436063486623812) (lf 3490135)) (node (node (lf 1302673) (lf 102263037575222) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 7305676347593705472022) (lf 3691421747) (lf 3691421747)) (lf 123710025212121) (lf 92368037265448)) (node (node (lf 729121) (lf 954868682575216704) (lf 729121) (lf 729121)) (node (lf 4362575921) (lf 7969786166841337839658) (lf 4362575921) (lf 4362575921)) (lf 69826572574823) (lf 756690502929416220)) (node (node (lf 55528357404707) (lf 7010429355525432049672) (lf 55528357404707) (lf 55528357404707)) (lf 15772278987) (lf 3162383) (lf 7822284270745919422504))) (node (node (node (lf 9463472261) (lf 864790091213045812) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 6493929530858903093260) (lf 130303739125925) (lf 130303739125925)) (lf 12617996333166656897094) (lf 3424615)) (node (node (lf 3288604689) (lf 1080976068271767606) (lf 3288604689) (lf 3288604689)) (node (lf 4362526773) (lf 8191246163922941165590) (lf 4362526773) (lf 4362526773)) (lf 6778806339) (lf 116557292929078)) (node (node (lf 88521223397525) (lf 1008922871609426004) (lf 88521223397525) (lf 88521223397525)) (node (lf 5704884293) (lf 8560226103384309628990) (lf 5704884293) (lf 5704884293)) (lf 62129454063665) (lf 8633886960198017777692)) (node (node (lf 810742502000967812) (lf 7969687068957837836296) (lf 810742502000967812) (lf 810742502000967812)) (lf 121510062301325) (lf 3195179) (lf 1080956277062664232))) (node (node (node (lf 1630343) (lf 954862083894837300) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 7969786154746709934100) (lf 11879702699) (lf 11879702699)) (lf 15034163412) (lf 3359091)) (node (node (lf 84672462880915) (lf 1080987063388209206) (lf 84672462880915) (lf 84672462880915)) (node (lf 12752216218) (lf 8781505950983259668512) (lf 12752216218) (lf 12752216218)) (lf 62129454243941) (lf 105562176798784)) (node (node (lf 10805829783) (lf 131948912345174) (lf 10805829783) (lf 10805829783)) (node (lf 13356253318) (lf 8191327255104513048646) (lf 13356253318) (lf 13356253318)) (lf 1085498367650955440) (lf 85768752775196)) (node (node (lf 22542605918217) (lf 7969741112153366380552) (lf 22542605918217) (lf 22542605918217)) (lf 6375989319) (lf 3391803) (lf 94563771793452))) (node (node (node (lf 1269899) (lf 1053941275965554740) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491159056) (lf 7010483406417541988374) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 14832803997) (lf 3408255)) (node (node (lf 954862087519248516) (lf 864793389882146874) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 69823350956087) (lf 7969930278730879074340) (lf 69823350956087) (lf 69823350956087)) (lf 130307900137643) (lf 123154362843232)) (node (node (lf 123705863938193) (lf 131949851967588) (lf 123705863938193) (lf 123705863938193)) (lf 7047159877) (lf 1007723) (lf 8855247895680004816936)) (node (node (lf 128104447385737) (lf 8560172030501967134728) (lf 128104447385737) (lf 128104447385737)) (lf 7583965261) (lf 3375437) (lf 864785694911365164)))) (node (node (node (node (lf 1204359) (lf 98962892046388) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 6493920523659648335884) (lf 1417261) (lf 1417261)) (lf 12544308436063486509076) (lf 3440993)) (node (node (lf 1433739) (lf 1008911876090232886) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 7305766419586253045782) (lf 1482805) (lf 1482805)) (lf 123710025113761) (lf 98965106901044)) (node (node (lf 102815008792731) (lf 1080969471202197568) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953567408) (lf 7969849220534656024624) (lf 12953567408) (lf 12953567408)) (lf 69826438291503) (lf 6641602571436743295004)) (node (node (lf 55528894341157) (lf 7969660047360073564168) (lf 55528894341157) (lf 55528894341157)) (lf 44535388921925) (lf 3277079) (lf 864783494277496872))) (node (node (node (lf 10000375941) (lf 864790092957876276) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907620) (lf 8781505939988143390732) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1777753) (lf 3391851)) (node (node (lf 11879456909) (lf 116554944118838) (lf 11879456909) (lf 11879456909)) (node (lf 532535) (lf 8191291199919214952470) (lf 532535) (lf 532535)) (lf 13134604255219359170596) (lf 123154362794038)) (node (node (lf 720662262378037388) (lf 116555078467668) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 7674737355146901635140) (lf 117111747289283) (lf 117111747289283)) (lf 1657386792259289136) (lf 918820090991263772)) (node (node (lf 88858040197222780681601030) (lf 7674566185375712411656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8707854109071898132676) (lf 3522861) (lf 8855491090059883266088))) (node (node (node (lf 756683911430455428) (lf 1008905279020646452) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745452199) (lf 8191237155624174780436) (lf 11745452199) (lf 11745452199)) (lf 14899970202) (lf 3449251)) (node (node (lf 5704491029) (lf 131948912345142) (lf 5704491029) (lf 5704491029)) (node (lf 4094124085) (lf 7969885240535582031904) (lf 4094124085) (lf 4094124085)) (lf 7047274537) (lf 1008922873824018516)) (node (node (lf 12819095707) (lf 123152148234336) (lf 12819095707) (lf 12819095707)) (node (lf 5973270597) (lf 8781650087062056714310) (lf 5973270597) (lf 5973270597)) (lf 1007699) (lf 774711498508697640)) (node (node (lf 3288670245) (lf 7969759126551875895304) (lf 3288670245) (lf 3288670245)) (lf 14027448519) (lf 3309887) (lf 1080958476085542956))) (node (node (node (lf 42334217805837) (lf 1080962874132447284) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849705) (lf 7969714098252183502870) (lf 132503030849705) (lf 132503030849705)) (lf 69825498701903) (lf 9060532235)) (node (node (lf 86871553228934) (lf 954865382295502906) (lf 86871553228934) (lf 86871553228934)) (node (lf 96114251527134608588390430) (lf 8560081975002093977638) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 129758144315562) (lf 9060532324)) (node (node (lf 1008894837821505680) (lf 666609718516678668) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 5973352457) (lf 1933532) (lf 918826688061030440)) (node (node (lf 1044928033423917192) (lf 8560181037701221892104) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 101553901350691461298487312) (lf 3539277) (lf 954857685714108460)))) (node (node (node (node (lf 1335435) (lf 837768492509249588) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 7453151215494289850380) (lf 33538124898341) (lf 33538124898341)) (lf 120960776315076) (lf 3375461)) (node (node (lf 1695879) (lf 1080969471201902646) (lf 1695879) (lf 1695879)) (node (lf 1482900) (lf 8560145016600784257046) (lf 1482900) (lf 1482900)) (lf 123709622460577) (lf 1053941275965161483)) (node (node (lf 12550660251) (lf 112157031956556) (lf 12550660251) (lf 12550660251)) (node (lf 4765294659) (lf 7305793463174249873470) (lf 4765294659) (lf 4765294659)) (lf 131957436268718) (lf 774704904660156444)) (node (node (lf 99517145063587) (lf 7010438362724686807048) (lf 99517145063587) (lf 99517145063587)) (lf 1495237412451287052) (lf 3522845) (lf 918826689671823400))) (node (node (node (lf 13221666949) (lf 918833286741590068) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 7010438369321756573716) (lf 3288719403) (lf 3288719403)) (lf 6510288983) (lf 3539307)) (node (node (lf 14026940553) (lf 123151745466422) (lf 14026940553) (lf 14026940553)) (node (lf 434217) (lf 8560036935707285307424) (lf 434217) (lf 434217)) (lf 61029942616135) (lf 6845546507)) (node (node (lf 990879889489035404) (lf 1053958868151615572) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 112163408068740) (lf 8560226106682844512324) (lf 112163408068740) (lf 112163408068740)) (lf 132507191877809) (lf 85768618295324)) (node (node (lf 783718705347707014) (lf 6493992579054663139336) (lf 783718705347707014) (lf 783718705347707014)) (lf 8707854107422429315212) (lf 3309873) (lf 810742496698466348))) (node (node (node (lf 92368641532038) (lf 1080962874132316212) (lf 92368641532038) (lf 92368641532038)) (node (lf 16040452263) (lf 8560181044298291658772) (lf 16040452263) (lf 16040452263)) (lf 1843421) (lf 3391869)) (node (node (lf 117110136283283) (lf 8456552502) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575917) (lf 6494001601647080685604) (lf 4362575917) (lf 4362575917)) (lf 7584161833) (lf 116557293273172)) (node (node (lf 14966841503) (lf 1053965465221382240) (lf 14966841503) (lf 14966841503)) (lf 7047094343) (lf 679987) (lf 7084360464600666636328)) (node (node (lf 7046832169) (lf 7305766411889671651336) (lf 7046832169) (lf 7046832169)) (lf 14966972619) (lf 3473729) (lf 837764095536480300))) (node (node (node (lf 112711552966797) (lf 1080962875072053300) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751733905) (lf 6493992586751244533782) (lf 106114751733905) (lf 106114751733905)) (lf 15101321375) (lf 85768752300043)) (node (node (lf 188437) (lf 1008908577824047162) (lf 188437) (lf 188437)) (node (lf 105565935583390) (lf 7305793449980110340134) (lf 105565935583390) (lf 105565935583390)) (lf 15906726061) (lf 9060728932)) (node (node (lf 1008911880453062800) (lf 972874284790382640) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12101532535097922191368) (lf 1720444884831944766) (lf 92365688061992)) (node (node (lf 58827831877675) (lf 8191291192222633558024) (lf 58827831877675) (lf 58827831877675)) (lf 1080987069898670284) (lf 3424597) (lf 94564845912108)))) (node (node (node (node (lf 1597603) (lf 837768495193604148) (lf 1597603) (lf 1597603)) (node (lf 11068316686594672508964) (lf 8559955859918876213260) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 52232775721031) (lf 3506533)) (node (node (lf 7600842271574581133446) (lf 1008918473160097846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405351) (lf 7969876227838769135638) (lf 3691405351) (lf 3691405351)) (lf 1013431976446263456) (lf 105562176487478)) (node (node (lf 10478020867438799962132) (lf 116555078352980) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 7969885257028256448574) (lf 13624713411) (lf 13624713411)) (lf 1974385) (lf 7527082315773431414812)) (node (node (lf 99517413499013) (lf 7969669054559328321544) (lf 99517413499013) (lf 99517413499013)) (lf 130305886871749) (lf 3227943) (lf 1008898681950879784))) (node (node (node (lf 581639) (lf 918833288486420532) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 7969669061156398088212) (lf 3154468903) (lf 3154468903)) (lf 6510288981) (lf 3441009)) (node (node (lf 1812127763) (lf 8456421430) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 7453340377673756033056) (lf 34638576050203) (lf 34638576050203)) (lf 13208364209916567371846) (lf 102261426962443)) (node (node (lf 4228112411) (lf 1053958869493825620) (lf 4228112411) (lf 4228112411)) (node (lf 6912925767) (lf 7969930297422576746566) (lf 6912925767) (lf 6912925767)) (lf 132506789224625) (lf 8633941003393546321948)) (node (node (lf 95668720124038) (lf 6494001586253917896712) (lf 95668720124038) (lf 95668720124038)) (lf 6376005711) (lf 3473717) (lf 837764092583657516))) (node (node (node (lf 221195) (lf 8634085131775761973300) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 8781623037976501747732) (lf 62126769446957) (lf 62126769446957)) (lf 15101305045) (lf 3506557)) (node (node (lf 810733704834072708) (lf 7822284280641524072506) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094009373) (lf 8781505953182282924068) (lf 4094009373) (lf 4094009373)) (lf 61030076604459) (lf 6845808651)) (node (node (lf 6510092321) (lf 131948912361572) (lf 6510092321) (lf 6510092321)) (lf 7047012361) (lf 958517) (lf 8264952085320225423400)) (node (node (lf 97318121824393) (lf 8781505937789120135176) (lf 97318121824393) (lf 97318121824393)) (lf 16040845519) (lf 3457353) (lf 864785693166534700))) (node (node (node (lf 7527046286980976582794) (lf 1008908577555300406) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8855234388183685070992) (lf 7969741119849947774998) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1585320401457315920) (lf 954855489039663144)) (node (node (lf 270357) (lf 1080966172667330618) (lf 270357) (lf 270357)) (node (lf 4362592317) (lf 7969930279830390702118) (lf 4362592317) (lf 4362592317)) (lf 1080994218401956012) (lf 8456552459)) (node (node (lf 11208532131) (lf 6051162634893771505672) (lf 11208532131) (lf 11208532131)) (lf 129206509478091) (lf 3482023) (lf 7084387486198430908456)) (node (node (lf 129204227498147) (lf 8781623031379431981064) (lf 129204227498147) (lf 129204227498147)) (lf 1080987069898653840) (lf 3359063) (lf 94566456541228))))))
set_option maxRecDepth 524288 in
private def p18848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30ae031805d185512ce0318061096530be06d829a985b09c41874c2b87d20e52614c32d0de1309e031806109e61bc437c84b3894a12ca612c689184713dc2b74c2188b6114a324c6290c910c16019807a82e702ec0b9417d84760c142c6817d05d9307e2318136983b009c03d40ed818a03b260dc14d018a046260cc4fd076d016605a8058982f030c0a281270231305614b81a0970b00dc5c24c1388ce15ba608c3dd0695162605e8588981f13d42774c0d800e2eca605c00516f52f660218bd8981314f42b7448f813a0fe20b9c48f02e5301e29f83fc980b11942b74c0385e6027a3d8c24b02ae1ec2600c29501cd2ffe05a8b7a97fb144404f4bfb89f215ba5fcc34501dd2fde0768bf5800e2dea2c0c58105812fce1ed834897e313cc2774bef85120b025f6c46508312fae29c856e97d3007c19b4b8984b2146a5c2c41306712d8e0a98bb08ccb2e040fd46618036197e14b81a68ca713dc118465180562eca327c0bb02dd1936309847e8c8702ec1fc463380562dea2e7c00b0b9d189e2b28b628c3700a45bd41f980c207e2272c4c517110b0e2b482c289c70dbc5c244e18ace138a259c56709c912c62b384e08683156c25841fb8ab612ca0d7c03d035d01ce02e8072836b01840fd403f807e0d020d9c03d036506c601e81b081d700f40da403b807603aa1bdc06306f501c602e80708527157c149440b8aba102a207c55d081d10362ae840c8813157420441fd80c207f22b9c5650ae50b062b482c0880f157420345758aca15d225ac55b096912b62ad84ac895f156c25746158c9e189a301c64f0c05178e327861a8b3719342cd45d98ca2178a2e1c5d90b8516be2ec85ae8b2f17642cb46138c2a184a303c6150c0d17ee30a85fa8bdb18542f645e18c2a17822cac6150b2918b632186328c53190c31445eb8c8617aa2efc6430bbd1876321861c8c57199431646238cca188a2e8c5d10c55166632985988ad719842b5465d8cbe15aa325c65d0ad5156632585588c9319242ac45778aca15da5c9c06917252e560348b9496d3011c5b44b6f816e2dba5bbc0bb16ed01f6032807c871701ac1c541bf808a06fa0ddc045037506e602281b8837b01140de420d80d20832102c0690409081e0348206841301a4104420b80d2082a079c04301e5015e020805680f7019403d407980ca01e203fc06500fd03c602180f081df010c077411980ce04621a3c047068d0d26023834886870c841a14be7816e2dd25f2c02d16f92d6e0228b5a97c70ea42b74be1828e2ec60218bb08b6713d42b740ed8086051c076413f854204fa2d3c5b30b4d2afe07c8abe8c1300ac5be45cf803e069a1a2c00f003a0d122cfc14b091a05ba1a5c047069515e605d83fa82fb18242e7413f848600f409f857902fa167c32685ca97bf0074003833897bb02d45d940538056014a5edc1df0172011402b4bd9828e027a5ebc02d16d52f56129851c8f6302f41e8809e80b300b40f4805880a3027c00280508bcb194c2f247af80d2091c04f46398f561ebc28687b08b9b0b943b545898a7e0a0a2bcc2bf05d9020631c85cc8003000404085890af12f4e126851c97a3010c0aa80ee83f30afc0fc465980c207e22e3c6590b8d2f3e0ac8310809f021c049804e8b1b16340404bcd8c0e185433645f58cb217d22bbc46d0aed171601380ab16f50b0e14682e9058516062c085c4979700ac02a4bc987a6027a5e3c02900a92f16326859e978719942e24bc181360bea5b1c5770cc715ac5b18662977f2d7430b46478ab2191c30b4bbd970212ba32dc65b0ad52eee32985a6977305a4189426581460874132458b8b1602022d1c5a30c12176a5dbc1f711fd2ed60148b7c96eb00ac5ba45838b0616ce32985b2809f00a402745b7805202cc02c457b8af616da5d9c041009d162632985889763030407646478cca191a317c57b0b4516c633381a98cb218ba0d0c1a1001206a20bec17d035d161e13080810b6219442c3464183ca0c4a2bfc08905f506de022825502fe06da02ac04100a90bde2bf864085eb0bdc04c82f4975f119420b4bad82ba12022ddc6590b7516062c086558caa15aa5d5c3eb1753195c23f4ba7867e109a5d2c4810caf18342bec57d0cae15aa5d0cba109012e8e240855d0802183c2fb8408974317d432c860c973f15942bb4b9d88b615ba5a2c507067e2d122c9c5930bef193c2fb4b9b884e2e662f985ff8cca17fa2dec64f0b7901d6234807502ce04ca5cbc43901d210a25cac25104092e4e127820687ff15942b985290cc6199431d43f787ee022c1ff4b918aba10cc2008406866b001c00e8334971f00dc19e4b8d83020b2a5c5c2c7059601a40c08251040d2e265c489f506ae27aa5c4cb8513f20d6c4f44b878116026c0b74b8586da0d544f7458f8c72163a5c1c55b096a2e062b5861b0c9e196a1a1c04707aa0d0a5bfc5410a9209341ef809e87df0eec1f74b7d81662dee020805082ef0304070417182ee021c0b84b7989fa15ba5bbc48f03c70f441fe4053808202d40f1805296eb01040f3805296e7093428d4b71892a15ba5b7c3cf07f92db60208b6896d7010405b805096d30f3c1a14b6789fa2d96234856e96c7199432a46198cb218622d6c56b0b5a190c32e4b6189fa2d7e230856e96bb19943314b5b8306093c0df4b59886e0f945abc33f06e9) (ReplayFast.packedGroup 6 0x322625284ac990f118c24e46df82921b7a62dc43d09a20cac62d44058aa610140fd4c858ada320e0998131005e01f2640c105021212122c9c1250b26103263fc30f04b614aa63cc5e30c7d31ce2f985ff08511156639845498bf01ac0328019000a31e2047c091011e01ac0348c5e98fb033c62445818aba0a34174858094e303a45388105134131ee1f48ba898f30ce41d84c7784fe0c4a63ac3e508fd1156048808d00d6019c23c845498e701ac0338c7188ae114a637cb5d0ae931a6174868898cb0cb42564c638bf6101a2acc5fb0ab1318623483b498bf13bc27884f30a3516fe30e85be9867019403482751865315e032806718ad316625284ae98af118c0b4813298a301ac033845908a5312620084350811310e0748435019e10a45cc8408986f192c17b8528986713ec11845c98c5a1722618c64b0c3a12b2615c18b0bd1198e33185748b0315a416885809853014c1894c27802a02340774c259886196a5e7cc67080d2e8e127818303711e76019807c8f2b1e7419487948b0307dc2c04ba18c1a12021e2c48d08f10c6e1e2831b097a00fa2c5c2430286162a5c7c0b915df052404f4a638172052c04f4a3387ba0d224e9c2470446060410246ff8dfe274c0e58aee939702cc32846ff83ae07240ea89ca8df71b7c04f806705951be65548aab097229f2378c36f06ca2a7a374c03501c91b7e0348251013d1b4e27a84ec846f08dc13085a70cb106d611b817b042206d2366c09d01161b260dc800917651afe2928266818b053406280ee8d6f0b840fa82c4845b08b4348c0af00f90a16246844e84fb0a14044827c8d1307dc2828b0c8cef092c17d46358c6a0c4a337cb5d0ae5127e24d849f08c20fea31bc2e1179d18d63d884a08bdb10c45d145eb854629fa2f4c4a3095d179e2008431081116a62518507095e1304270c6230c2d0476200811c89671004218846d174210221cac46d0aee048e24081218c2619b208ec4310aee10242fb866881cf117c2b740e388be105a030c0c302310176073800701c5016e02e805f0dfe018433b81230c6e18b42cb866b02420b6416f82dd0d921a243488295052e032408e815906220c4c170822b04ea016c37d86f9072714142ba41218246048431a41238246018433b82df09661a2427b8c3082470e54090c3930b2a0174030867700be048409184e102ba1ba2270c0610cee111406786d2873f0b842bb4395872a1bfc2b284b3073e1972259c05b18610e7e2ad86f080b7018433b866f00b60b7c16e82d30d121a4435f8201052e0a5416580350332030c010838909dd0e5603086770dfe1594378855b09661be432e84f705be1a22030c45d00c215ba031c25105f10186378839f0df61bfc03180610b5213dc27e86f90d9a138431a85ed072916b623a838a8b53117434485a905b60b4434886bf022a0a541658b8b09ce114a2d4c55b0dfe15942d6868900ba01841108185031e0a54348439f8b5211741cf45a988ba1bfc2b285a90df615bc27d8c270d121bc43168c570ab6192a2d4c45d0ade16a42f386e918561bc4366855b1865179e2d4806300ba16ac369855d186630a436645ab888a31722d4c6ff0aca018c03085e70bd618ac27086f90de213dc2ad8c650d110e7e031805d0ade13ec61384f90d121bc431b86350d9a165c2d785ed171e31621cbc4f30add0e4e1c98c63186d0e4e1cb839f07261ba42d48689072e10f42b784fd09f61b341fb86f10df60ca41f38b348b530e5c1cf85a907261ba42f480c918be16aa2d4c3930dd217a402f82df05b60b4462486770d221afc36980d5087a1adc08a86df01e203a453143938cde016c2d483930d1228cc16f82d70cee1b240b484a109360c4c3d8831087271bc42d4806300ba15bc27e84fb09ee1b3437d86f906520e4a519c5a9072e1bc42ad84170da60cac51945a988be318c369439f882e1b4a1cbc397073e1b4c2f484150b522de434446318bc618c21cfc39f072d16a62f483970b521b4c1cfcc6300c601742b78441073d28ce6348c608b57157421e8c69081d16a619280c9082a312437885ab0d2216a402e8061044217be0c282948b5316a43158c508b570174030818f044216ac2de85e3052615540fd439387ce0e4a1cbc5e90d9a28cc20a832500c601741cb85e70bde18ac2cb85af0de212cc37c8c25171f032402f805d00c2312409182210cee063c5c74c6d806e0cda624c2df05b619dc5c7c0db0d2128ce5c785e8867b13f4199c33300160cf21c9c393189212ca1cfc39f075a28ca635c0b100f917a662e86d318c617a42b74c698dfe1594633c5fb0cb917a662e86d300c6157402e8c330d9a0c9c2f4839698671bfc2b284fd18661a243168c6598ae192a631cc6308ae1ba2631c06300ba116c36683e5064e0e4c2f4c5e90bee31865c886de98bf0cac3784c5d88b2106262dc5f50c3212b42a9840698b31b4c196839698af0b6c14b869098ab09e42a14c538b5a0882628cc330add138628284e0989f05a41884c4d88b60e142264c4b88ba3112624c62b0bcd311e2fa846d0c1a11fa622c115089d310e2fb8408988309e41894c2998520e5a0b3c4570add05860b38161013d0e56031805d07ce0e5261fc275062516465e18590987b08042764c3b84020b1261cc2750a8930de22c86d2986b06041034c3389ea30c637c84b30de1)) (q (ReplayFast.packedGroup 6 0x349e28685729a4b03fc2404d23884a28722abc5570525343e687861e9a4311b42b94d1f895214346724d1d84f20c3a5e9cbd30a91139630986070bf6100423684e49a3702640b64bcf8aba2f3a68cc3f30939345e1f085010a81166e085844e8327166c0c94d15885e158a629c06f18a5344e018807a9a2316fc1494d0f8bf6103a674c3cd19d13436170830e98cf319c2074c2588023092685c32d15f933de67b88749a1311b45d24d078ace15f2682c567094a2ef2681c3cd0931337e04d82f88e7f1cfc66f4d018016069267fc271046933f600e800b01c933ee0e284c099f317ec30f4cf785ce204267ac0bb07f924f62838572926f24f4283893699e70acc153877c99e3111c2b14cef8a0a143449c4ced8a0a143443744e5880e109c1a6847e89c713942714ceb80720ce2674c3d90a89339e281893a99cb0cfc25f4ce386562e42316c62d0cd615d2670c5070ae918c631884ae8e7f0b7416a873e99bf1c9c16c882a99bb09d41874cdb90de143443b4cb98ad2159c40e46bf8aca159c43a4661818219822d4c4c70b5102fe11d80be8b1702a435f403d807a162a1a2c3dd0689327605b861a94f70f8453d4c8d89ee32e2039c02500e527de1af89f698bf323464e4c4388c2317a5c7c24b171d0f162008c428483052c1e241f9848207e266bc45d19ad311622c8c4486330eec18c43b988d20ee266cc4c70bd105ce0a5817299af04542284cd587d211fa669c169190d33460688c48999f15b420b4ccd865212b2615c4cb1855332e12481bc82ff05fc0dd4cc9816201fa663c179038a06ba662c45f0831040e081898094f70d6465844e594f61392603c2cb04462e2a271ca7b13f2138c4fe4a7b980e29ea48cc3291231330e63c852a983b05e412181ae972702ac60e438f8302068a18cc319071e0dea0c1c183172533060598056997f13d41c184ea84f709ec27d8282997b02e40b6817504f60a0c2318b009977054c17c451782fe06fa28ac515013a145a65cc201045d00ce0198078931f263c07d8a3e996f00b45bd4cb580160d2a28cc097012a13e428c4cad808632b41a98359153932ce232841c8caf195c2424491892215ba658ccb106ca0dac5a14cb1965e0dc45994caf935626bc1a689ac995b010c020899919570d344ce49f786ae27da039c21d00e532a62fa840a994f141c25f4ca58a0e0b9c2ba4ca386a62a7a64fc35b06ce278264ecc9d16620dcc5994c9d86d20dac5a44c8d86a60d7c1ae8b38980f0d741ac835f16a12d1e04b8085074a27b41fd4b4193de0d3c4f34b0189f615ba576c413140129ee53d836f06e22d2253dcb3f06e62d0a4fbc35113c50ee627e8077077127b6009800309f20cda4e4c18f0969270e27c84f30715261657686ae8cf70ae433d46d5894612b2368c401174d1b3e07b899a8d4b011c352835906ca2922352c0470082262c1a689888d0f010c0208c9e8cff27243438047008619fc352835906ca040407d8a3b08262a6a352c9c90cfe1a1c02380450086010435289c5132a03dc4c2841313851a9633f89ed0d0e1b3c1f283eb0daa1b4435d86a5134313e460246d181d21b4236ac6e109b627da368c0970126010c020847913411b3e023804300821abc36c80e913360cfc373467f93da010c0208013000629ec58083390cfe1abc3678b410dc919fe00980030d0e0ce4368804300820fac36a84db0cf619fc5a086848dab010c02086d50d761bd45a0c32b054a2662576c3eb0d751b460e0801300060ce426e86d115da0ac40498085008601041f2832b0d4a266427c80f916ca05bc4d546d18da219fa580c68706ca004c001833901f6011c0218aa786b22a6a53dc687008a010c553836501f6280453d4aa7808a010402389c51402270e1a689c29403004c001833893db1a1c0208c9d13da0d641ab8a0093db011c021804113da03ec55349c993921a1c0238041193a27ec1ac8b4695fb100420349c98d0e327457e836f13912bf6355835515f92bb635881ad0ddd1b4636881ad0d4d27de34086ab035a1b7228cc4f50a3127260238043008227ec4d0842113d91a1e4fb8047008a010c0208c9d0d0e27ec4d089c913da0a9421086aa8d0f27dc64e8097010a158c576868709b60ff45a08c8d0d691a1e340867b0d0e0cfc57e4aed812e021402281cb03aa2c046038aec932703f44c949f7993a27da64fca35193e03fc650c0f91301327e0218a350082260e4c980f7130528d6082810101f628d264ec097012611e264dc097010a0fe45a98b9c96ab0d4c55149f7888e025c04289f707f230145a9c097010a0ff427c83f893ef010c02089f6969f2d4c5a684b9169d2d4e25d84bd16a927de55780fb13ed2d0604b8095010a011c02283fd0a362c045a084bd16a53236022804319192bf6023804500862a9c1528afc99332e7c326c64d0cd9325e001801109fa069a647cc8f172d3256111827a992711742b7468b8d0203a433d46798d160aac15886788d1719ec15b868a992305d4536c043008229b44ce80f9135d29b608280fb14d9323e2ff860a991b2c041528aae8e832e645cb41b182f209140d84055805a015209ec09b011605d205fc30103ae099a01dc13d017e00ea346c161190d19d633a80cd01a21d0233ac723019e2112338c68d0ce2034433a468d819e0334346459380de0b7c2c94c8b8656) (ReplayFast.packedGroup 6 0x1abe68889c881830a94357404f8182013c0774db9805203925fac0f301e2021c5fa4db78b8a07aa610c4fb045d14261c28c2088df142423785729b6b03040784db384ae06f26d8c15301e5340e23a8d03089936be01c81a6995318041928ca89b5b141c2f486ed0c3231fe170863d18fd361e1f3832918f314a463c84ac99d30524059816e987b240c1c946498c9212fa604c5650cc51446674851109d52bc6314866a92070b844814aed85ee12b4653834d0a511be61c4844c8ddb33845df8cd88b0f02a41df85868dd700e451542b398121bac15482b311311bae41782ad1029093e034824f013d1b9e05b848b1b0d1b9622c844e8db317d42ee46c585561aaa34dc59b023d109e20084268c8f0a7c323868f0cfe11b434d46af85462bc2341c353166d191e14f867f0556108e355846d0d790a7e14f86470db10a7e14f8047008a010c2118a7c8c8f0a7c33f8047008a010421280fb13890a7e35782a5187a1a0c04b8085008e010c020829f09b60ff42118aa313360d94080836f153628ec5768aa488471b9c19f86d8853f19fc61e8683012e025402380450086010435781f103de061437686e50aca156c157829f0d8a09e437386eb0a361b642518cd90df2108c3234c3d85621aba60cc4fb04ea150a57bc2a5084a2bda481c25b061d168e27b8c3c8b1708f42c5458d80ee3062039c0a300e5044e22e81128af7159448143b388b2105a0bec55b174904ee09d817c87630ecc2b683b086370a8460e40bf847616342bd80be81d712f418d85a301d536ae2ad857c866b00dc19a80e0979302ec5e44da9888a1262185c2d704be0c2a6d3c19b052936961268a6297a72f4c2a04a2d80ce019451643b780ca01ac1db4d8998be27946c489fc815702ac03e48df91be2c3c1848ac29b4705a460f416582ca0c4a6d0c1370266030c3744d9f810a025c1fc4d9d88da2ea26cdc1271b330b1c0a480629a8704dc09980d51a85364e0258376920715a42b389029a87019c0104b0780ce01a41654ad99b1a151a516c083011a350a515c06b1b2528a65148b07145a086456d4a299452084410e8a2a945328a410a8ad89b2f0b9c17287be8227044c2274209848e08226afc0871abd36560c0820a931f263c08080f7133d364e18f80209b2302741024bef859e2fba1ebc3d708a5043612c851c818f04340988147018d36261a889ea9617044422747938a9236242a1477f8efa1e1417187928b9b1dfc2e6876c95bb2c3c56e82111615363e06a80209b1b0224045851c9b130f4c1fc4d8787a20fe23bfc2e705d21dfa6a4c43d086e2102630c07718c121f617282e710f933ce1f38b5691bf0c041818aba8dff237c174888a83b31d5c0ebc6ff03b2075c0e689be8eaf35143aa82af0ead30662348c18999f11742264c098ed233cc3c94c0385e2300a553c4410876248a1ffc50507fd16b608a806287432a74553899885e7312c23182f3074215bc2d684ff1b0e312c0b484630942302418945ad9b12312c231856f02d2333a1d0c2f3074218c42d64d3388c615ba2d6cc4b022a16b21d0cc4b08c615bc1d084fe988b34cc6a445ad9a5a007c2318c450b5a114a6c5c089010e0be26c4c4451895333e25083a5199d361e625844505e5361618e83469aeb07c431981ec9a9f085c14a4d4d809626f2672c50319c9335e27f856e85e70bcc08a8c4b08c62e2c69682951a9d16c62d8857285e70e8408a82c705e20bcc03a43a19896118c1d0856e80eb353462581151a5a01d4008809f06fa11d466b41a9898e140c0d44d0d88ce1062682c2791a192f3628283eb09a20ffa32ac115058d18ae01c8337003e068a2d8cbcd0851085e0cb819d0041084e2828d530b6212c20d4c55b035215f432a8d050c7a18ac29582111ae906a6109863d0c3206a462c82171ae931be30184288ab331bc31d440d8ab210326c1c2b5108536062f18cd89aff22b415789049afb0aac4594d7b8bc2187a091c123173d35e628284d30ae635de5df8c588c6311a45fd4213894a14ac109821b0c6235d26b8c55b1ae118b63168d749a8b0ad46a24d75894a12c26b9cced0a0621c2625c45d022a312c2298d3907ad35c62b38b811911088616d818f139208842d786208743117408a82c700c634e40a48451074204ca6b7c2ab119d35b663c852e9ad702cc09b4d69835a13026b3c467022a114a6b2c61f0bc20de26a7c0090036353a6b1c40118e5358604584789ab304546ac45d785ee175a6afc09b07f11916322847e991f323c23f4d5d8c7e14aa07ac0f50901345e30686671a2d356e31d85289ab32e2c14a4c47887a311c5c84d4f81ca353a68bc46d1a2d355e236893c8c8b184c32240638596018c1634d558c4618ea6a9c5050ae535461938b909a7f060469f4d4f826204d4056807c87af0f5c23c4d4d80ce005c6964d4b81b60a5a6a4c7bb05ae20aa6a3c06700ca04d26a2c2ab056e1db26a1c1750265350615582b5111d34fe12382069a7b0c7c1c54d3b8c9a15ca69cc157058d2eb62368bac9a6f0cfc6534d3582ba2e92337c6550a0e11b43374d3385aa0b6c3f14d31831e34be15587cc8b7b16f42aac555052534b616582c704a2081a1adc36d06ce0d6c5974c6d88b2105c62e831f18d934ae22c856e9a53032462e4c3989f630e2631cc630c3d345e2b98d1708fd101e21e832b080d))) (q (q (ReplayFast.packedGroup 6 0x21c04c81e90a7e09fc1fe8b611b8500f6016897d17ce28240158a07007e282c07c8a0302a605340aa80bf1422281450e8bc500be00f41e380a9142902fe01f8a0b02a628441508cc681530f2c1e18a21142e0c8460840698a6e0ff201fc03f140e00ac0a38068807f00ec09c8159020a25f40f081df01f2287c5078a030612029c0a9814d02aa28441868a05143a017c01f8a19077e11f429380bf0d961b0c24e856d0a9100fe01d810512fa07845eb8a131b9200fc50a403b807600b44be40698282280a01dc08700ad00b60828a07028e0c5a015cbe5142600ac0d88a14805700b40e0802b143e02cc0e98651141100b601d802d17b6283a016c0b30056287c22a803b00d202a45108be5005a284429181b519820c0407641b5943e284c1e781b481db00ec0ed8a09005a284411d8147016601041278a0d01da08440bd8a0504c6169c0fc40a984ae375a034ca03198200ec0168a1103be283c15180a8807700ec0e180691429070e5f28a13036300ac01fc351143d00ee5f28a21007600ac50f8a0b097233040e08609141212ac0d885a50ba2136201dca130056287c28f852114320d9c50d849716de0982015c03f142a00ac01d8a10807f02cc01f8a0b03c21b240058bb2807f02cc01f8a21182201460058b7a807f330401f8a1103d2283c1508051140602a605480fd143501460598b75141233040e0803f14220c6c5e285b503d2283c180858b14320f3c0a38bf88077070c505803b198100ae0158a21005a282c02883d308422862016c0b3005a2ecc0f08a1f047e0f2450a402d805a0bbc0f082bd143d0bbe00481b8857b284c11f826186a2285211fc0410166052422a8255013e0f3c50c8be506c6284a01fc03f00a106d61b18a18815302a40a0c0fb12f902a60a080b30bb62f943198b7b00ae28745098a09001606d42e580a8836b07045e28c1d14162da40f08a1906c6287a054c23b06020bbc2b88c11144101a65be800b182100ee0598b751412070418d8bc50b6a16842c7859d177607a450783010542090c0bc802b144202a4506806904a606d404d8145028e29dc01d8a04836b094c03480b300822f2450c8421013d02a601580b316ea2824262896f12e2084432c826304c20af40548c3680a302cc0208149036a28540158a2104b201420dac04101661b7c5068b75141233040f48a0f047e05e40e081ab02921b9c0d7859d177606d41ee8a2109be0d0c50b403f807e282c0f086cc807f0f541e78041016605241ee8a21063200fc5074319848a02cc5ba8a0902f206ac50b8a1903922f9450986e7035e16742f2831887bb096460883dd0032027a373c0b314160a945fb8a02807700ec50146c98d9a0d2a317c0f91405176e5f28a13091a2fcc50a80b30b3e176c1a68a188bb71b9c31881e28843022c11ec34d196e284a0e1c02b144202cc12b81e10d9100ae01f802b141d00fe0f48cc0805702cc0158b6b176608f450c402b816632dc50984210056282401f8a0b03c2015a01fc1c3007e12f42ed862f036110862108a030166051c077800716d62ecc50c823d03d2283a210c0b30842109450d8a1d17ca12342cf8dcd088d29de059804117b2027c501814b1a450f265f283c8847b08f4537c35912f90f261a88a1287330e6469e431781f6280a11ec23d0a4a070405481e103ce282c50484bd03620d345e28a130b6a2f941338309140d00fe25e8317079200fa513c4f91909245648a89e506b22cd248ac34d06a627d2488c03501c1242e48582b510c909ce27d82731bb50b8e48a890105c6235a47ec8d112220b8c47e47e78fce224417488e48fcf0b9c17288808fbb245417382e511051f4e3ee87c10fa60ba43f347dd9b2e1f4417187dc944737b40de4993932626c407d8a6e932704244c94215842a08641088a26842b288c10a8a769bdb145c0f94b0b88ba2c2a534c10501f629a26f5c02d1765328618f8338946b0b2c0a782c48e871d0c068872492130344067872a920f202c3e4818f11811c36386815f02ba1c22386c78b02b61c32478c8b511e20b8c48348f591ea22fc1718908890f158c279848709e634ac2234983946a32844c14487890e15ba6f4c359069a279a6f3cab101f22b4a6f2c363167d378e06d84671a8d314632e8595023d08de0548236801b3144006806500320054002801701c2039422e8d42996313141af8cb09bc312442a449f1897627c2605c083181512ae50484ab14250cee00c800518a20cea6efc0f91359046608c844c9bbb0df423a844c9bb7066c1174d8789a2361a6ecc295052e00d41014dd787ba2f626eac10d0a89374e28085a29b4b05a424d4c31894630c26b6cd6d0a8135de6bb83928407080410181a295c311942d949bb93760d745704be980122fa26b6c3df1b4934e66b684b482a3054469c4ce5899a3392055c56d0265009e01380aa973700dc20b4afd95fa10045cd4dd1806e037a6e7c0c3089d3736233841c979301a41298bc88577083c15d8204922b245447382e9112506e612a81b89b97094c1064dc9879e0d226e3c4db0ac51f2e24c80bb093506266e3880d03121f2a6e3c18d03161eca6e2c0f9020a041c4cf4dc3810e026c1fd4d3d879a34f26e0c359147536f60038dbc8233054408c4dbf82aa03ca650c0ff02b228d4650423782f6084411b4dbd803a0cda6ddc0b50625) (ReplayFast.packedGroup 6 0x40be885e8a17000429a8cdd10aa10ec000853510be0b8443a846d0aee19b4309850b0901150627d8c928a17056461f44e5999a0ca46b244a78002110c42f43ed8a0e13620bec17d10cd01fe03f83ed10a911ce41d83e908fe182c5ae8d5710d90fb643988750002217c1f5886d0a2a2fcc5a283e383c60f44043847880ff21541f1800110aa217c21b800110aa217c43a86bf07da18343058b5d0aee0b8466e853500fd0fb6000885f10ea12040ac8c3f08fe0f8442a84f908e615041f684e51a562122239c0010a6a217c43a86bf0a023484204c07f0ccd0f8e000885f087221d435f883b18ea183430786130c060fb41f188110a6a2e5c2a5857c8387052c0e143ed898a187c26d886710da1d942518c2b199a1eec41d84fb17390f8e60c823f0a020f8469d407f9b56219a000c855000211ac03f887310ea21b4266833f0a26219a1ccc58f1055077e2c58ce2830f118c31a8c4e8003061c0008875088a212403f887310ce0cac0ca886c830f01fc2c7882b06161c9c0ef845f109201740678441030d077e2c7882b06161c9c24d816303be212402e80cf1022215407980e9086a28fa0efc1df0931074e0e983368617118c6d24193832616120efc399076500061f080011092064622f8da880030f8403f88730002126423083e71075061e43a887310da14542838a5e8197128c6b440018b2620ec42a8461085e157435f840100021c9c06784090bee15642aa4001880221d41f08461093a0564217807f10e61a4c34b816910560f8c1f68b670f76219c19584d105e62074172830b03be17542e9850b0c3217d45ae84b5095a102c5cf8191030e129c06584730001164e03f83e710e515565bc87ba8a6f0f4c054421d88ae126203fc6bf00fe087429b8441049a20ec193855d0d7e01fc10e8d330e4e1cfc0678c66843b13ec4338c45049a168441d407f849a20ec10e85a70e4e059c2b684fb10ce1eec0378593088a371c3e58765034201fc02b85548b271c9c424805d019e164c20088548b27093441d83270e4e087458087bb00de164c0118159199212722d3c24d10760874231816919a6310424d83e10eca10bc222804b10aa21241938d510bf2177c1bc84d510cd16965cc842a8b4321b42ccc55b0992128c5c08ccc8b1f0abc408458b99f212b22acc2df0cb514de073884887330e6422644b188c2346210ec855043a11144248401085e11ac4368ba70c0217d4671886687eb128c26484be843b219c4368855043a1a5434c833f17e60fd441d846107e6128425884db0eca10ec0258cc113d50fd6436833f0992128c1948ccd0c3e17842b184db0eca10ec6c9421d88d615b427c84fb10ce20ec3dd853710aa0ca42ac84a10a7a0fd429c886d17e6132419f8b3316261e745f48a311b5e08745724559865210bc222884915fa0cfc43645558316012c4bf4537891a219c2ad84fb08d6215423a85551056311429b455582b213ec3dd84f91076219c0b487270ab221241d98c5d0aaa030c6e84559865a100406785928aab15b462e845303a6270a29bc87519ee189a0d9c1b3167d14d63dd82d105be207462587268a4f0f545ad82c48a47034c08f452187d62d5a12ec4af0b7e11f2034c3d300d1093e12e824e8a27128c49e8af1194d13be27784eb04a6146a26cc5590a5106562838194896335b42a444ab8886110421d891a8717104c1df4215871608545124175817205d223ec289059e0a4a210c1151a590f760f583d584aa06fa1e7c14f05f10f2e2228562879313d45b243c7831e18642dd8555095d0f0e08a82fa863315746334317862e0c643cb43bf806e33f419c438b80da085453a821d15050cc6004801b01c10c6e0448d1a86330c9c3ca431786561e52186c743019e033442342c19aa604c65df8c88805f04cc0178130821b12c42e482c0815b2f5408682c480f702b4017807a85df21f444642ed89e613dc14042bd899a13443d242bb8992133c3d3426388ee2c2a130c01f040a082c1298cbe84bf13ec51342578036001c0d1424f89a6141c6618c2a849b13e45af423f89f609d42a4423d8a262ff211dc3311965084627e823483f3117c25041df84be0c2c2eb852a83a7007400580de839b073451e81011339073607b80fb1319070e5c38478836b27ec4ff857113b506ce48a836513d506c627d84fd07f5065626384a318f105e66e2899282ab0b7c629414184e20c4a09fc15708f104e627b820109dd040e1c28c0e81db13f463040bf931e03f408481028153096457740818a2a146c1ec84ee80bf091c64a403f8a7615ba01ec535049a0a0a01dc0b500ad00ae2748dca804700ec4be802b140e008c317403b862e008e01180f2805b0e2c22d844e804700b44be8023142a026c0438cb516f5008e0118a1914de008c50c80870479008e01f8a0b007a287c0e680230076283c01e8a1f005a25f401f8a0b010e014c504831b02f228440a98a03054a017c0d94023805a25f40158a07004618ba02fc05100bd008e01f8a0b02a62844121814d140a00b44be803b141e014c50481790b4202042ce8599007a287c0158a070272021c04c8bd716f60a84181813f0956002401182ed141a0aec0ca405f89762db450a403b807e00b44be803d00be00ec12d81ec80bf021c319403d805a25f40158a07007e282c02f8a0f0472029c01e405f8136)) (q (ReplayFast.packedGroup 6 0x2aa29bc3310531000e0018536830f000c0c3467980061a3211ec003047919c600186ea8153000c054465f800628aa323c0031a8519060018c02842f000c10b451980061eba273c00314c5129e00186fa8847000c5c7416180060582179c0030f610b260018b7e813f000c04f402180060082151ca49149e109451c429f96f20f2417942338006026c6e1868c845b0b84616419189fa01dc11940e5833609c414d81f3176a0c4a04bc459072d025608a8d671926139c164409380061be401040858006353a023cc6519f2342a022c45b0b65010e0a2812702d901061978bae8023060432f400f800603646c7400380220a54023800f000601140208445091a03943434041808e02540218041001e000c05f86a702f101160238003001e0254022830b01be1b1a022c011008a01042b081ef0cf1011e32382950023061404a8011008e1aac33e86e10dba1b6c2668dad0dc5011e04b8011010a28040238041088e326c0d9408583220a7c04980850086010435e86ab05621b2c340816f09b6036c37083eb039906460498085045a33c204bc0110d8a1a3a009c4c71b59004604a809700220214049804300820a8c0bc80bf01b605bc22f856f0ac6038c19284c5030a004c0018b47066e27b40c88ae10a32129c235830f05c2108c30b8b5d0c462e7c37e87030db21c02211c695096a03a435d86f48547025c0088093010a1114116c6bd052e036c0b786ca812f004404a800f0006191c34f864102d2037c6624011884608b404a8097012602140078003052e038415186a508c605a46278a01045619dc00886b50d820fec35c82f2845b010c020800f0006191c072822d0ce21a1c05f84970d0908b604a80031a66118c0b48bb91b42325c11644238cfe0a7c236842319361b5c02380450026000c19c86f70d620cac57b46d989523392320c0950ac61b6432086788db3025414b831303ca00442b6845f05451b364d1810514e51b2e021804102f21a1c20986c18d82011c0208a6d0d620d341b28dde8d9303ec07c89b28d8f010c02080be8d7b2d4c6028d9e8d7313d45af46b1808e010c0208cad07421af455146a5812a003c0018bb901c11a16500804700821a945298a4b06a62632008c09500060044342856e8d1719dc1884685862608ac0d1467d8d6209341588681087619f434580430026000c19b868506522a7c158868b0d711af61b2899a8d77011c02186ef0de60cfc2818aaa8d73011c02180410d82125c1d041df8656128c0ef46b598820252358c095010a011413c84db1ae91a9e0b480de825f01f4097421180ee0842341c0db1b9919ee2ae8c24812b1ae404a40c189460cfc25684e1194d025635e80c10d06025c04a80470cf6136c28d86bb0d621ad428386ab08760cfc353844516951ac604b8093010a0ff44c28c908d4f1ac402380430082004c00183390d4e0cac4f080fb15351ae615786828d3f111432346958d62322435c467b855e19ea151c00f000634cc07040c1812a024c17c8047008a010c36382a30d2a1a7c1af80c1151d1a7e02280430082270415289968547011c022804300821a7c15182a1132a0d7c53e46c78d06025404982f90d621b1c15786b48d8f011c021804109921b1c34f86ab067e2aa407d89ee8d8f011c34a8b21067e1aaa361c1c9136d1b06021804114d2266435fc0f913551a7e02280430d330a8c1508a808d2f117c24c4695808a010c2d3c5a715e91a4e22b83968d0702540498047008a010c36082f90d8e1a7c19f80c1151e0a8453e46618a0614a232cc4a3098e12b231acb7309d916162c289f90d062d0a2c2ca7b0b0a27ba0e3c4a309aa071a317cd550a55179605983128bb701bc01145d786a237922eac05313960c4a1e0cb3916920d345a841db83b62f2a1dec30306122a221ddc3bd07820eec59e45d395aa2b4425e8ab6829712840a58498838f18742ef862906820ddc0e384c2860b0eac18245d182720f642d145cb92a6251c23689668b9321a415a890e83ff13dc0ff84ec8b7f03ec07b89868b7728dc08089968b4f0a9454b45a1859e1c4a228c44f0ada13b21c3c38708a111d65a78b0488a3115c23a84508b0702f41fe43af865a343c6324033876a00cc1d7437588662e4436c837484cb13242518ccc80e701cc2c182648b2724243a280cd10990b06160800087e70fcc2a4458f8fce23f208cc11908a5162e1748b9e8a6f02ec29b452385ba148a289c4c70a250aee26682ba8b0b0d5c6f4451188ae340a285c4f30a2101a605e8068848b115c6ee413b84ea3082095c459089901ee095807a814f029c09d40eb848a03aa0d4c5670351001e0038660894f079426e41b3836624541ae8355069e278a0d9c1b3094e0da41b089e8894f2cbc1b789e0836706cc598447384aa06f21cccd7b16b10df62368c9882fb13ec609400180020e6203fc4d5067e128c0d684c28003000442f8855086e215443a800110be11b40be887308e6204422d885510ea000442f846d00fe05f443980e9089a113c1be80c507d62abc1fe80b7017629c20b2c27702c905f643384a710aa000442f817d0e4e05742ad850b0d7e342443a455589f22e7229ac3e509c9102623682e90c4d05f6000885f02fa2154236887482fb21540be8001189632e4170850b0002217c43a84090aed05f6188843b0a1600040ac8c4b1972) (q (ReplayFast.packedGroup 6 0x3aa2cfc3870fae0c4a1c3c387052911de1a18c1109e10e1e11e81e5033a09dc2b18cf1052e038406183870926167c2274387847a06740f2829701c2030c0168cf10d721154136827704f20c4423b83870c8112de36689c5096e273225dc6c9020a03ec53584bb14c911de32282fb07f611da37eca3309e118d61c48322847b1f8411e434595f62be41a68afe847b0a5414b87010c6a00b4279803501c2005400e86fd061e05243278545068a08f40b58447067206ca37ec2750df91c0631a8c3f0e0118d614a8635005a0a5c01a80e10186080c1654081810213b231ac4dd0c69094e12982048c6b00b42b18297006a18d422380e10926308c12b463586220c4c13f864513a613dc31a48e7976a0a6a439cb39166a0dc44f246bd937a2b9c1ac8ae2833f00dc19c402d852a00b40cf86bd1795067e0cf8873005a145c3814873833e21cc001802c833f23a4016819f1b8e1c0a0cfc02d09f6067c47488e710e60c3c0a4829701c200741a383390366193e5b8864e91d321cc016844709b6124c580870291cf21cc016827904ea14ec3d384e50dfa02fa439c02d188230fc38140039866000a424c53d09211b3625c89f08bd719141a445d58baa07240e589d08bab271c0ea8aea854b23ec4e340e581ca0a941508a9481cb17ac579402d805a17540728cf10d621a9e31982948bab00b443980e5805a23ac2ea802d9092239c48a80e50d4e158c14a8297033a065c0708875003a030c47483110c8a19dc0ab802d18e11b2636486cc922b33c4424c29511ce06740cd81e50d4e2124189830f0ac2239c3538645052e0d24070801d0672115c6e78b770365239e473891189ba158a473c2950e06067c223856116c20a5c19980e101860074473890f868e1612484c01d0016038247ecc01053523ee57c835315f523e63048c288447088c69f48eb853600a45da8dbb176523a6249828491cf124424b8313180e08ac13f48e583aa07440e58ad689cb1394223487583e20f54187487383ce1be614d80291801161637c858490db03ec6518aa490cf03f415289c6874303ec43383a08d7f1afc1d0486786ca2d521eec3dd061d217e08080fb1b81215601b803905352126189857f061d20ee26684d1125e232c3fb89610b0223e2415cbe5062514be1f5852e903b317c5a048118c662dec06e829a9003141426c47e788260a5a3f2c465175e106419780d701091f865e38bcb05351e5604e808b170e31da1f1cda7052a0a5c0ce819701ae104420987950ade13fc1f18381089a0ec436280788fbf2edc3fe44e5892615ba1f3c3e709c91f7631185f28fb3033c3ec47db91de07dc3f747d98656343c64545838b0633d41894645813a2f0209fc157027e027417d452f8c8a14ba0bbc295052e00d40bb47d7970e33d21f1c39b07c604aa2a9c55d0c96187419584ad0aa62f3a1bac3e706e909fe18983110cee092c13f47d5898e128c1d74375864e0cfc1ba47bf860214aa3dac5050a1a23523d7c7bf0f5e200a3cbc7b50f2d0ee602b85c5178e35aa076c3b90cbe03b23e5cc2f01b6305216ac2d905aa1c623dfc2d505ae1eca3ddc96312ba32944b2466187d619823dcc127089d051e12481be825f03cc0628db5010e051c09747b585b20b5c38847b1845e08d45ad8db6818f03c406380f288ef115c23b429f88d20a7a1e3c2db078d1bbe16886ee8f5f0b6c3e047a79b6a0a5a3cbc72d05be1f02166c2cd0fc60b4447442cd85ae0b343ec426989f6039a106cb2113ba0d4c58d419183220844134820c841308240f647958d76085c14d47658a0a18f43338c3d0a55146628c82c48d23312c3794031806208a611486908e8b36d4662470f81e636c40a3831085a70b4c38782d10e351d0e39282df0f711cfe0ae84848e4f14144b04717850e221208bc11708a50b8e3ee82e28dd7288c0f846dd8dba0b5c16687d68dbf1bac36f451784f207cc0f8851704aa0c3a030c061052d1c4e38982d1059e1eca389c7bf05b62002007c295032e003c14b447782c611da1e7c2950e260f3c5c54713852a30d41624703852a1c0614b86fd84ae2442169c2df05a61ed211fc23f045d128624d84a08df713f460246f9996227dc4f0836313d11bde35d82968deb1f7c48681f711c91bce37982cd05ae1f6a379c7e505a223aa377c2df05b61c6a375c2cd05ae1f52373c58111f500c60188035026d1b8e04580788dc309c45dc44a18f720b4416f881b18961c9224dc2db059e0b743eb8c4b0e2d0bce188849b05e6128213fc08704fd11de23b849c847f344c1184003983208fc0018cdc8dbf1f7c16888e48dbb1f8416888e68db733e40fd46d786061202365c01f0016068a363c4590232030c22946c5810e358235dc0dd0d75069611781a504611b065cd84188a8715b42a146bd8c12310235dc0d700411ad60ac82e102451ac60b586ab84ee0c4a353c295033a2e2c14b86a5818603822bfc1490afe05ba1f9c4f907e512c616f8daa8617118c0b48bb9189e30fc33b8157029e334c2588133005e31aa03bc07708d204ca0c3c16918ae061c185469f88220a5a0d2c03103491a5613b826d013d1a3e2b682348d1b03ec07b89908d0f051c07946858116026c0b6468198da04aa33fc1ef17fe07b233ecbe50b8a307a0b0c67902c2027c0588c1e8467023404c809b029e052411986790752) (ReplayFast.packedGroup 6 0xcbe1978a9501f6276a08cc119065f03f4084899682332c944ed8359163d0216197808480f31114010c01102e2008404186a7001b003461389828043369c010405398da1b1a010c02100a60a5c03c811883e3276c0828ac2823300440b8817702f101e601481191801014e2238021804201e40298011079e0a54044881104de065c29381f080a701e46e38297082201e402989a11abe01841eb4053852a065c37b80790042104c353805303ce2b62209c01d00220bd40b8842509b6045c1fec4bb0d910ec655e80f9151d0a9613681dd06ae0d8c58b41dd952603e45604079804200440ee8295052e0f3c0cb819d0d76022404e807907fa0ec402082a48763104c1d8838105490ec61d882a589fe34aa0eec29503ba079c2b181dd0d4e021c0308297010e10441eb41dd852a065c37b81dd002205c40bc801d01e1077614a8197002205c423b898300220a540cb819d08ee1bdc0108171082610442b784ff04d20a940ee86e30691114604481be8043369c01041dd87620d0c1524117822e041407c8996822f299c07d89a88043045c14a819d00420a5c07080c30a11008608b802101d7136c6784021822e0a540ce8197002205c41fb851102ee03ac0108347052e030c0ee8063010e18cc0bc41dd833a07740cb81b30d4e022404586c5040a146c2284511822e111a272c4d109922354157891289770b8c264858e84ef156c5de411983ce33c208bc295032e067437b801d0022046414b81170d4e1b1422c8092822f0074078817108b20e2408b809308f20f6c1ef8323197e09dc0bc4119803a11641c48118896f02640438280890703145b182c688ef1bdc00e8425818a2f44372431195722b1c2928ac084db2a5c07c8ac482070d246c8810282c70c3c188826d02c6027a1c1c383181d1076281872687af0f5c22743ed95420d3455443e387d6229a1b9c3eb09050db646088f712a21fcc634895486d31fe4467896712661b9c4b142a587420a921b3c68b06250cd65f0829684ef104c19a413f827e09dc1b9836706da278a14dcd8918be327c40e402d853600b41a9836516390a6e58c89d506b22c5a06ec0dd1345068e2798548827f09dc09f836906c227e209fc9e706de2cda03ac4f31bc100c630488e68023004401888f905350046018801101b22ed45e386ab16f500c614b8011034604fc01883e3088e0a546278bb9049611a42d980750252301c17d8d330467055c1194075802204fc01883e3088e2ee423485b3189e092c0b48133029e2d8403a82fa87c71f9c341403180220f8c1f68bb908c605a414d80311b450fb600880d907c6313c5dc824b08c605a414a82290266053c1e143e3802204fc1eacd4b088d04fe0088187052e0a542b181a309ba0794189830f025a049c625813f089d0f4e55686f1133d0cee0e1833b06650e6e4e88b1506b22c4213bc87304ee0d8c1b289fc84ef27d41b58b508347068c00882770fce0cde318833284ef004413b83370677036c20c433783462fec1994277834600440e1c46708d20cca0d1c0110386068c3418bf31b92334c22341a38386068c0088683088e2ee4424856f0a7616120e1c563034600440c3856f0a76312c18785eb03462fac0d941a388ba0042095c9a1066d03765588365154100b64eb834d13b10046008802d10221f8413b85e48153042407e899a812f01ac18f86f6805b00b404b812b00220a541cd80a9033a065c047841d0dee035c1c4832317e6024a016c29501ba215404b801102562b846de833b17d2197c0cd81e506260c3c3f381c30d621444016410386861bf206ec0110ac20eca04bc0970529000e0018c3e81531a7c2b14097802204ac04b812b01ba02a401c81028153004406e812b09ee068c0548c5c87371f9c2b140dd89ba04ac00883cb0ac62b841fb829701ba1044611838f0d9611dc2c2423d89ee34aa081c62b071e040a0d1c01101ae066433881390d8d04ae14a81a3025609e411e81f189b607c211ecd1d032e0f52095c12b034600441cd89a10c55068e09584550022068c1cd87e708be08f43f28cd6873700441d981a3088a00420d1c1a305290a9665786bf01f232ac4cd41a383460a9426d8516854b068c0958011054a1b2c4d0829701ba0cdc1d942a5834604ac008856113420a5c20984110ade1b2c152890e870f1b2425d84b6854b14f41898b870c85068e0d180110ac624440f2845506261f940e1c1c30d01068e00881a308aa0f8a134cdc907360c8a0d1c01102561e542c184dd04d20a5c06e81a3003e243a134c413182904ae14a8011025609a4008812b1b4e08f626e83ca825706640088da7047a1374095806b06861bdc18f83b3015213f41fb8584847b09d427d8c3f19ba05240b780bb1b1a1512095c23d00220c4c0e1812a847b00446d384dd0456158c054c69f0add004600886f911f20042016c641172a13c40548312802308f4016801109e631042728dc680230e1c11e80110a6e0f72008c23d033a00440eec33901d700740ee4011805a08f40ce819b002203ac15281b280230d0c1a38a33003a13c40708010854b08f40cb83870ac221d2075c23d0b3e00b41c383130d721ac41fd83cd07a60c3c170849716ee37241f087a70ac613140758aa70876110449083ed123d0776070829681d707046c481dd054a21b44f5899f13e627fc4fd8867084a))))) (q (q (q (ReplayFast.packedGroup 6 0xdc458c4005800a0a540cb800d1b4e10840188004801700ac56a4005801a0064231800b001e351c0648017000a01943238c271bc60244041808f00220bd41a586a71a660ce405f8071036200b2038c4ff1886125c197400b852e003400c804102ce007413180ef0016007c047801105ea032406d80bf00ea01c42b1819b09fe02941c08ccf091a024c0ee8357076101d66d38011011e00640b380c9001a036c05f801d04c603bc18a800b003e145417a846308f6082c27f838d0702091463883490252049c08b81e916d6079c35380a103ba0eec03a80d7157e0dec2ec85f107de03e418840d795222a14533821509be0ef43f1407580ea2b1a05fc5ef00f902a62df85ba814b0e94134407581f2041454c89df0b8a01d2047c00d014a023c00740a5801a0a5c06d8019052a34cc27a8333032e369c081863481272a5c13680fb176a277203ec0790b1e0cac0544075818a0cd40994027845201f4013809280e3013433f84510d4d00c60068b070062003a00cc00d18960062018c11508ba0e24229402b81f22aca012c09d19bd006600680110062003409e801f0056004417a800d003232fc2bd816d04c2009405283251a96046403a8147017e15f4333817b01ae01c426884c912d21ff447f88d50b0225b20a3c2f5165a2c340bb814682330b8c2c784c902a902960158019001a0094052811882f706441b4417392ae25ac2bb89488233004417a801f197e05b4341826100ea15ec0b986df06d20db408c857d07d610f431e86670cae0644586852d06121bd20b9c683003e32fc0b6826100220bd40b980d706562c6c5848177899213443ef896882e7004417a84e51659029600686830056006465f801f02da009400880a48297128c25f84e1095d02962c7855b00f20b8c2bd832b09762cec36a80bf1701009600c800d003e00ac65f816d04c215ec00882f5098a05cc6a58075035200ac00c8cbf001a007c0b681771a9605cc2628011004a01c62bd80bf01ae12ac2a94025864a131465f801f02da004417a8261161a00940c284b50c3218f430e81e713be0c74591807506b214a40a54025871a046c14781c115be05ec5b283ad074a28bc59480a5004a01c410c819283531b7c1b4836d0c9615f417b866707d614a40c8c41d121a1eec466411991de24d449886890fdd0106020811881af035c677893682ef004417a800d0d0605cc00e829503ce03c4223832e82e71314006801f003200ac65f816d002205cc192815482e70044006802b003232fc2c784c5003e05b43418079065605520b6c19b032105562c7855b05c615ec3e986d50c3a052c2ad864b03520b320a5c57b0d22192a0a3c369099a20ec4ae411997e6333a076c9d501f62a3205fc6f3059a140c36e40a980f2042421a81188127022437540199b4e006427f8c9300190066005801d0032007c015838909d613c42b684f7040a026404e8479012501ae03580a9162e0d8c58e406b964202fc59340318062003a015ca33005501060358321001d00ae006802b0c620102034c64b06322f3c30e84048083051c015800d0a2a052c42a8d4b0672007c00e8041033603b40348210829713d423483b70b1a003c1308382828f00ac006806b0702003a015c00d005604f61ea8dc6825f036c22341198b1e01e417181090802128c36d840a8057369c09e802b001a004408c83330676070c3ce80db025e04da08cc13d0d4e0fdc0068119036504f6044808b0a3504be09e8241199d0466341844680631174516402b80620034035800f003e00ac139819b07b214545b984f70f6100c6006806b001e0c7c341800b003e0f6400882f5023204bc223803080eb156c03a4109821223d204bc1b303ce025a018c4ab00620fdc1fc8533016e0a6a08cc4e9041500c600881b3012e171401881e903c2079c46f80e514521f02084c2ef05d221f447040d79282339c49f40b58f6a234a04bc0b506b6025c59b8355166502d61e085d7166a0d5c598409786c20d3c5a1408d93ba2c9c1ac8b2080f323c437f82e505ce21ea03ac55d12ea1f6c498404d83e6051c0f7404189ea303c12984ea8043115c2cd4007800e03c2006c00d0d4e0134020802111fa079c2b140218042003401886a7016e07e4020c00d0d4e013403c88fd0336003435380870022013403c808d11fa076c0f380b70116362c04480b500620084020829712122e1403a8096817f0d3458d40a986ae0d4458c407580ea2b6204bc3490a360a9425d82e31bce174c07c83ec811b0a5c35280628083001c077400d804200440068295052e369c0cb819d011a158c6e381e5008203840618063058e021c04d81510292127a020c527052e120c14a8185160e117c35d84170ade010404b831d09fe05e4342831b0af2146c0a584f105f207d408c80bf015203f40848355133902fe072839b06021f0444888990e5a22242ad856502a90236010800d052e0a540ce8da7088a03840618b8b0d2600340088297052a0674010844501c2030c0318da7013212dc2b086ea80a705240bc400d8022014c041808d02da0032029c053052d021607880be80a7014c4848011010a008414a8177042e035c0bc849502e6373a06bc909068e067c0d94085852e02140108493182e0a12042c2971b6a004417a81171b6a00442b083fc80a70a5c03c802108be035c20b808500a5) (ReplayFast.packedGroup 6 0x5fc665815317460acc0e78add037a36cc0dd8b2b03fe0ec46108638839f054c1b28ba3058906f63a6874f054e1d420a9cccb02a607540e8817f15b5054e0a981bb037a00240448bb282a727440e7817f137904ae0a9805281d704ac67540bf9afe22b41da879b01d6241405f87ed034a093c49240eb8f3600146c140bf915a02fc16d8843000a0eda05fc31110860ef42af80eb1256249c05f892487833384481852a877b159449643bb99d23472075c0eb07750436254850d02190eee45683b785621e6a188c311002224121dac0110552210a188c2af1159093e493892d1256093c18887ec849f156c2b2824f0f36001442182db017f063c05f4311924e131c1da83110f350ed6263850705fa156c2b281c1000a30b4138884305c2004c3318185059e23b40388c8d12510a360628dbf089d04360fb828d02190ec628385050f510ebe1d481b118d5038602e80e1006a0a5212fc25f0add0eb638580cd0eb50e4e21986d080e30e4c33582f70c5a35dc0388800874f00443bb82af0f190e6e3b482ab0ef90e6629a8101075d0e0e1c18385055e0ac4008878887170e2c19983ad1b450e364e588e6871311b43268d20870b0ac4155875c87071dcc15b82b910120044446436b86d60e0c1f68ab087070d441ab8a9c86d72aa455183631535037606e836b132a12e44d2436b86e20dac54e401d80a236141a38dc9003a03c41e9431d8ab60c721c0c4d1099a21921b7c4d1099221ba100c6990b4d023e2838b5d0c463384150808e821b0ba408641a589b6000a09dc4f3040209d409d81a5171a11245f843558d7a26ec1b7835513710dfe21d8d4c86f702cc6f5437982b20d6c5e3801886db04dc09980c31b710d6e07980f1010e30320d3c35b06a20dac4d641818302069c002838e83f707ec49e40f5886211b42008d210b62199c33685f50c2603d462443699b7e321a018c0431b31005e018801713b20d8c4ea43658b9a1dfa1b0c0051746010412a82c486b72b241af89aa869f0dc41ab89d68697010412582c482eb05d404c834a85770d3c26b82bb09aa257a1a7c2bb057a1eaa1a5c0b905050d0e044848e86771db4074878880a30d241a3808b00a108266ca82088433156c10c43398afa091219ac43702450b9e2368320824311b41f5812085cb0b94173432397e60d0c22643219a4e2bc468f4237899a08da126c3eb0499048623f812112790936266824c863f157c3b0431d8aba157c42243198cbe0ed210ac2db0429077e200846d03bd0c5616e8d348607047418184b283bf077c07f80f918e6179a0efc401090217b430780f718dd067e2698507033e18fc29581cf03bd08d6148823485cf0b9c3c743118a0e004c0cf81cf1ab90b9615c82e485df11b42b28d090c6e189a173c2b50ec50b9615b8828838f338c0e385f885a70cfc216420b8bba183410541678aca059a166c9a10eb101a62ad832b00d1090e12188e50d8626d2121c1cf038a07444df4235898e17a428386ed0b52185c30c824316ba18f449e85290a5611c42c341f58282124c611412586520652036c4f7059a11f40c28235045e01b40fa81250b222fba166c5b90b822f0c2ca8bef024a07d40368652854b344466c403389ea022c1bf83f10065028628080a08537063c05042298c7a199c11442899916138436c420b88820fac105425189920942142c437175509ce2648c8b09c2347a050c4c9014104c6282857509a204c2136c32907320992128c3eb04a109ae1f5837c84d315946ce4263831e004a130c18f04ed09163068667048908de11b866084a711b428942518ab609362b28507186d091623686d70aed08a6283822883f72efc32c406980d215342a78c6303f508fe2b2866e846f355436c423187ca311a114c7bf19c108666b88b83186200040c787fa810713d462683850105085e1f58194842b1594108c18f040b156c102420d99da0002105cc8106f1067631286670339054601282f902a219e2041c08309d5081632d85bd04ed07e600f8d0082c71ac4122864102c5077e0e485a883bb2c8425e8af483b70fac39f41d385121c5a0d4cbe91b5d067e25185e30c2a33ec2f4419d927a107c653419b894634da0cbc7b705be1c820c9c4190d82074c20b40cb8996032a0c8c0050fc1062e26881de810313dc100808082f705a42318c8282ef0b4c37782dd0b4105b640982cf1109059e2b4878482b7115c227415588722eb20a5c0050e05051e0028dd8827b00143e5411f800a05f43e5411989f602241358251047e08c41d38544820f062c13b4103894a12a43d240ef800a05fc14a40db817a0fe206bc4d10aa502fe6c0865a814b25ec180897681430cfc0a540938ab61992047c4a30981020e1ef84ee80fb056c08f40758132081c51a4071846e14aa032c0c500c6054c1634041858a28d417c403193ba2c6c1b28b26805700ac106402d805a261c0828a42805b040407f89a8805700ac4ea835f162d00ae1b5835113ad009e484819e8033006407f80f9146d006652180f714cd003e08380fd14cd00361978497022d001e2c7832b00f100160068019000a001c231839716023562003c019000a093400c800d08c6001414a819b000e06740c2801105ea136c6e383cb004e0ccc14b80c900fa010422a800f064600ac24687b88057118c099844b093a327408b401786d6)) (q (ReplayFast.packedGroup 6 0x2c00883cb108e001c02e845706460a3451d8aa9099219d2010c0e9000e0f2c005801100ba008419f830d08ae0a34520835706a20d7c51e8a3917ae2602010c40101d2001c1e5800b0022158c21780090556017421586010b8e17d463e8d510e561c7c2308b6106460a340108a3b091a03fc535402188c219cc2278163021605dc161871a80130ac415587050ec60e14004875a8017001c2b183cb085e002c0028021055e0ac438487890f1e1e1c19d8c7d067e10042d2402180160014010804b05722234445872d1132224c0188c7d067e17e42f985df0c5217fc1bb8d1f084e0c9c44a846b189a2222010c7730e0e1de43b8876d18fa0b6419f80cf0041002e005802b056a0b5438c880f100e202419f80cf18fa00862f985fd0bfe165c213807d08d60082015c803111a222c3968893002f3344200833f0be617f42ff8597084e10ac23580f908ae113c085852280170aac157871d1042208c4148009880231f4074833f0b49001e02680170112002c319809901e600241a48563000e122c24b83cb0d92260c01580051a6603bc017803105721de426683870a621dea018c76d099e224a017c2af05621e3c26683870a621e42015c1130dd1002e0268017013203cc0448009000e158c24b829500161d5c1728057099e1b22005c2950012158c00384970796118c005808d03e5002e0268295002e0264079808900120d242b180070916125c125824704de2dcc12483fb0da600ac100800b00a602d423a857103b900ae018803c802f002402685630796001c03583490916125c231856f005e019c01f8087017a02dc0b086eb009e288c06c829503ae005c1b28ccf194200aa01fc463001201340038563092e15bc01780c500ce0f2c0358349013e06c40878077026e327403c82810dd600fa03cc53d066e1bac51181d706ca00aa03bc5c502520ea414b83fb0a7a013a017c133005e02c41d7406b892e118c17c82f51b16043c2b7825f046501360048463189e2ee40b48c57049601346698157013e02bc0998157078501360268c4f1772092c62b8169001202f4320809f061609fc0a7807707f501366278bb918ae05a4004846302ca1b8434a8157029e334c0998be302f500fe15d86c8802f00fc020400980120f4423183cd08990026045809d08c601e46278017008215bc5ad804d16f6015c0048d75044a0bb4103404d80f2313c04e801700822d6c231856f01160134176827b044607ba026c04d00f2313c04e8017009e0a5c2c28d9b17e6321a026c079189e027400b804116b6118c2b783cb011602446ba804f052a215401fc227071d005e03c8c4f013603cc045809d009a00fc51186eb03ae0d940358d85002d00fe028861b0cfa00fa027ca230dd60762026c4630ade027403c8c4f0136118c027849d197a001407983cb0116024401f834700a2007c026822b0b9d00fe62785850c3600fa048c08b013a0cdc19e8280809f01e46278563085e026c07983cb08c612341ed8091000a023402740918136022c04e809104f60b24141407988c6158c1e580250ade334c0b4801117e601e4046c5c506d901e6008838b0b09001e003807905ea0c2c5dc8d33046619da03cc00708c615bc5838079177205a432080af022a02aa03ccb0702a202642d640078caa001c3438368800f313c003834900f20734054810905c60cfc42f86cf131501e61e58563085e0d24003804f0482305c0ad406b811a0d3c58e835f13b1013e6278c871306045c23580c902120b8c03c8401072632a42c240078796118c2e28007176a2f1c002836c800f17146d1804f05ea19f4003404f88c6013c1dc403f86d601ac07b82e30b1e132401f40078b8a368c5fa856307960d2460f824106d601ac084800701ee0a8a027c5c51816118c60f8135028a02cc5be86090012149c0f684230a3100fe52d8a57069a19f4528403189920dbc2688031054e244a01ec5c9099a242a018c4c909a22352014cdc709b6145c2238b7b0c3608ea013c0a50062009c1b2802902fe02940138365006207c4014c0a5004e0d9401885b706f22b0a013c0290256175402781bd007e0ae40188be101ca226435180b902e20c6c342856304f61624273803d01ce06d41a48027074100fe096803f04fa05d4699822b052900fe01f8562809f04ac018802903720ae40528159009e03540788178809f05642ea804f020a271a027c1c50542072c43c89bd13a6273c15f89a7183605e2014c02917ba04ac02785b7037607240a641bd956a072c4d841b995e6072c4ed40a580620b1414a8297006a02941018222814b0a5c018812b014a2c3c57582a103721db446f85b717c2274407d8a8a8373029409582970baa16dc027814d957603e454540a5852e00c409580a5037205342ea81c90166013c0ddcab501f229fa0dcc2970602237c2db817f97c20cba052c031058e042c14b80c9025605fc0e4814d0602029446f8309060e25e45f08d9b01ca3144383414d852e00c4163812b0eda0534072417f852e0a5401a8031058e04ac5798301029a00c409580e50eda2ecc2ea414d829a2ec20a9c73b0a0e1ce2029c8dd11ae140c46d40319b160bd40298295052e00d45d9803116c605e202fc05f0695014e6c580570256014c12585d50ead014e17c8cbb00a504ae0a98d8b0372095417c8009176604aa0a9c17f052a) (ReplayFast.packedGroup 6 0x22dc03584f901423152035c06b0a16068c05b83f880d72314147855b020a0b3c0498907031a1dd40d288c3118e131c0354093820a0b3c04941058162041417e88c5051e241c0c68775034a30b446188c705c2131c033410581260b74625873481272314252889f0aca0ca4049409f92ba0fac21b809e81ff10dc13440fb886e048204ac04b087233543058b5d07d203ec2a5854f1752100428f884708b221c41c4858b06fa083440d82e1184602543a140fb8872323a07bc4a304c103ce26880b519c1007e26d801e814b069c05240ef8542130a073c77b00220abc3c840e5864e08c2019c46100650376264826c81b3133433040d785e60c4a06ac2590231032e2668cf2818f13441f340c188821f6205cc0b90f220abc3bd40b98ef60aac05c40bd85a2043205cc0110ecd02d625185070cce19a433586190c2a2bb2025c00b10b6158442e84a3101602d44308863109e141c046833f017210ec0748d87064a0074552804b106902e60c580be816b02d426d800a816b1d7c158880a816302d40588818816b00143c0801111c60ab443f40b1855621fa057cd730a5502ae088812706cd01c66a2875700e20ac440140a595a22b2c1a989b2813f14141c44099864a0232048c4d10a0e066c6aa8528811b1344060408999c633e41324047865a128c2638659008e18640ce40878196138436a407d974606dc11740798926122410e407783121d543a7818f0eed01c615c875680df1594200840c80d7341c3b240678a0a01c2027cb7d176a08ea025cdb5196500a66da80c68017000c155800a8043338457886d8803f001c13c85170346142c05b802907f1002e005800700060abc41282b10ebe007c28b884f01d221745fa8051067e2aa4264885a803f001c005886300060abc412885d10c2141c42780e9067e13343878aa914662aca005c0050006001c15782b100221e2a001c0070016000c6a0888f10160ae400287748007001c005801f00061f2416f82d10e6a312c43f40039186232400188c71182067c009877505220014405401f800e002c46188c9003e000c46388c10a0e15942ad819f0cc608b43ba401f800e002c46485651186004446089070946132413b400b8042159400f800b0ab6012c033804f087211b40ef888b00d604f439687971a6901ae3e084390ab6200c3d7818f1b562e942b5860101f203fc2e185570851019e010801f0016012c2b282b50572019c3d78dab101210e412240678ab61594002874f05ae158c2178339002d002e0058891000a0ae41d3404b8096013c15a82b9002d014e3bd80051025013e00f888c8097007c01084390096013c0ef8b0108b2222a027c04b0872008427d8d1708da15940af8123009b0bfc6d5404b8042083c00f855b009e012c15a869d0d42225c4498235047d012e027804d000a11b421c855b1006204c025880e809f0ae444b819f1125013623684390ab61db43bc877b0097057c09182ff047d00f644582b90ee1007e0088007004200f42ad8563085e013440788bb056e007c23687791162012c3e682db05dd01360038021007a013440482b7009e128c2ad85650992093413b88bd031e000c3e3404f8d521ab417e82db046a1f1c00188bc809b00842368007007a156c2b1842f0aca013c264833f04da0c84129804d0006068402987550ede0c54318870680a70adc0c48001090e2ba2027c02108da001c01e855b0ac610bc2b284c9067e09b41908253009a145c0288b4d090e1b1401488a4809b236440988a7062a0f2439d404b8ac610bc0018c2d0df60b840188c98807b158c2178565117211b4008880d0abe0c5439b82ef059e312c440402191a2235c01f803d102a008446e84c7117e001c678826d046e22a457088da8043008445f88d700061f44264826d053622a428084f918a900fe0088020807b205415b839a80630f941f1401f887e11b4668801f0bea03e45d0402191320ad415c8815000a1df200fcd6319a1005e40480050ee5002e40682b51121002655280fb01f227ac5da8ace800f002c00383cb0022017400480170e721ccc3988719067e034400f8a5709921cda00bc009000e0f2c005801100ba158c217802b002e008401882dd007a22f445f88ab0aca035c45c403d8016004400383cb00ba00240158563002e008401882dd085e00f446a88d71162159406b88ca807b002c008800707960174004802b0ac6005c010803105ba10bc19f801f14ae13344598401189217cc2fe85ff0b2e1b44215846b01f2115c34d401f9b0a01446e48349068e28cc04e809b003e03cc0df81cd01ba03ec3468363131100c64078809102a204c19f84cd0a0e295c5198a60802f0f2c0058011001200ac003805d0ac610bc00b880f10121d54267833f0096295c0288990802f0adc3b98779002e1dc2017c74f056e1eca010c003000e004402e82790a2e0fcc2e2805100421f0c3e387c50f9a0c9c19f882b149100ae06780cd100d008613c83f3004601bc44e88a3067e295c26488a080130aac00383cb0016004402e8563085e002401088530e42216442080cf0aca15740158857099a141c5308515005e28cc0fa840f14ae065c1a68c36805f15942f985f716ba15d42ac82e1185a1eda015c011000e1c841e5805d04f2000c28b83f30f6e17142ed883280430f2c0058011055603a40108847067e))) (q (q (ReplayFast.packedGroup 6 0x185c46a8b5d073e3372036c06d1845021e2b282cf0409020e154804480db04ec2e885a3171230ea01bc0450ac600dc04184db010e158c04184db064a011401584c505b601b40228563098a00ac15488d7042a232a043c7cd05521d4a036c7790f4a0a1c0364083806e0c9400a80450abe00ac2b184c5010e027c02d894512be258421b856508da0fac63d83ff122e020c4ae409f802a126c022405b8abe016c4e48c89095a1ff43f887ff0ff6153421b846d18f6020c3f4405b9a6218842e1861f0c26185c5ae805b052611f414386b31176235c46a83eb0aee11b42378d39014e02b2043c8c3129e1fd414382db00db063c3574037864a0054022855f005600dc6e3814104e230b40ac82e1013e021c4ad89590262255c61181c30e920b740368c091ba602c2043c015006e371c2b180d3028230b417080871b0a0c9401580cf07d629645298437087a0d74055891f131a13dc5708d0d1726079c67f40cf9296033c4b640d387ee0e8c5bc40cf823a15dc236866d0c26033c62e8938819f0564056c43706e5027e4a7894512be25842bb846d086e19b43098372810f00dc0a08c2d05c209c42b18dc7064a0054022828f005613145da83bf0df610545f4856f18460f740c28227015602b404f81270596033c25a8086819f185c3108b5d0b8615dc23e8900815b256c4ac894f1aee255a055c94d128a2524098894a813f021c25a861716ba05cc2bb874b05ba35c2043c95f013e258201bc015006e158c26e83330c622c0427d8c3f19ba09d41d1839d170e15fc2a28139015900de11e80370df6005448884fb187e337413a86431ba900de2b18015006e137203cc1150155013e3d680b90f52019c3d2403782fa2e1c61f4015808a0a3c0c3808708be005400dc6fb0325005604385ab01c600dc22f8187008a0a3c06f801b1b5e36140c98015009e01e406782ab1195033e697818f06a901e6043845f030e0114147819301c60e946024015810e16ac022828f030e038c01b80df002a117c06b4057960230fc24a80788077158c26d803b00ae05ac18940c591ae0aa43d64087808a021c15588d6810f15940228087055622c2043c045030e021c1558738810f157c16e865d0bf6334402ac2ab11750116008886500aa0114423887101c60c9422f8565030e158c262819316c21d0c570821880ab004443280110096015421b801100aa203c4388045108e021c41c80950ab6012c03f84590022012c02a887108da01144238563098a105c5808c23064a0b0443740958ab6012c2368467012a10e443782ef16021282043c01100960154438846d008a211c232886516f210dc2ad807f079218c40008bcd10dd01fe3a182ee80ab22ec429800505621e82022c0450022214a022c011005621c440780450e4a203c201805d01d20f1421a8a3f08d611b4062815b00950116200802b030e012c23687410bcd00ae06482970056011402a8d2900fe21c4423808710de033c0c3804b08da03d404a820d079220e2067c04501920a5c694830c810f011406482971a520c3403f80c9052e0114694884710e201540c386310096039441c4055808a032414b885300aa247c68680cd0e8d01560648297008a034442940458ac6011426d8054808b021c02280c9052e158c62e80ce80b301641bd8312819f2104491892109ba247407982e1185a098c3f54087808a032402a8dc700fe0a5c62e833f109a212c422850701f6128c28980911b0e012c23583e110620216230849880ff0aac0154055808a032414b807f0236015404283ac80ab032402a407f80fe00ac0648297010a0aac3824085856200aa03fc0450056032414b8d0d05560ac43ad404788e6011a022c0d1008a00ac064829710b2021c02580850ed21004435807f0fba101a042c08510b1021e02280c9052e100c0c38592810b371c43b818b10d50116015804501a20214158818701920a5c0678704810b03440428045030e032414b8dc7019e1ca4391832b011902160688045030e032414b80cf0e410116201802b01920a5c2b184c5010a034402580d30eba0404428832b10a235240d680870a021434000804509e613b41998b5b15f1040604280d101920a5c025891101a7371c42b88510656085a042c0d1080200ac0648297009610c42368b970c06183c692404799960c3a015c10b00560214086810f0222034c399873b008e042439a4047821600ac08780850222034c39d873302a6043406482970202011c3978b6105361c42088c10f1a5202140668730821f0434694802b0216061c08788ab116603ec05f410f81a20212086cd29010a034445840858192317406482970056204c4038297101e20240c5880c8057032414b856309b600ac404880f0eaa203419f8085021a201a042c56309b60152015c56309b60324015805597da106c6de8055010900ae068810f0c6200aa087c0d1115e22c4455889b01ba02fc0c3802b80561cc2086c4330656071a085c0c9052e2054085873d01a6317445a410b81920a5c40a8d0d01a222d2084c50701e90416318880d01ba2012015c0c9052e00aa080c80d01a61cda070c55b063d031e0cb82db05ba1c52061c8d5067e22f205bc0b905620ae444b40a193a6051c11140938186049c0704073872201ca035c101018d004e461806b118e004c464406b9186136c13c88c90a2e) (ReplayFast.packedGroup 6 0x131401887130abe01542b2824d0f9e011c467405591a2221c3e88569008d00c600184db185a050417081590afe2d9c01888d11152221c2b482cf0b3100c62b28031090a182c5ae8ce1114e233c0b68598805f013400184c500b21c1c0b380550eee011c2a0802e80ab0134038805907361dac167855f0006131405c850700a9014e10285510549013602c8003009a1584015404d8eaa000c262880309b6014c407880d102a1594079804d045101660e0807100560ac402bc5610005012625184cb020d011e16d80f6808b110c0ed403b89c6361409f40378a06336a015c5630012012426d801100562024158875c8057158c024801109b6002400a802b007600dc3aa403b8ac6012400884db00120114025805700760684158818906fd01162b1804909b6011c02c846d0ac6012400880090aca136c00a84c500b60ac40828719008a05543d984b10c19016e40681ad067e10dc57d8bf316050116008804505ce000202cc0110012005401580371029012600880090092203401180090092205400a85071012128c02c804b067e02446c3851307c22014235808480b3002440a801501f62022024c009002a00ac024803710b1012601580150046012402c8037002a141c251855b0012158c26280f31b0e0b841748833185a205c14f80c700a901660048015005600dc4284049806e0e12011c0110046002400a802b102600de074833f087600745528db514a900ce0088876804700240088856801300cc1d98009006e008c15580588047002401b8033051e00ac011818700ba01a46b74023801200dc2b1804900660a3c015802300ce172c02d8069949a0cac6be402383821b145f981e3012e06cc0f481e10b8a186c52383450046293452c8a45047201ca033c02b14ba016e02e845d00f2113a024c0370012012202cc8bd086a22ca01bc2b700b2158c01582ab006e158c26d802b0066016c155828f030e038c02b805d034201dc522405b888210ec221879901c61e7a02cc56309b60adc1558776808b337461f8b0100da052406a82fa806f136c26280450e9e08543be40338ac600dc0198d8509b60a3c00a805900ae337427d8c3f160205240e1857f02de193c0368d8d187101661478059070a22e202cc28f067e0aac0d0807708762b8a01bc033001235ba019c325001200540158563098a0bf425182ab006e237401987cf05b60f1c0c789c904ba189431085c305260a2c02484c5139218842d7818f05b622f425181c101860a6c68f84c30a1e06bc2ce8bc5177616d40fe8221043e028c133403380120aac01b88bd11ba005425183250056158c26280590066061406183410c2e188431185c31a3e0fd423e88d90a02168c4424059801200dc024c2b7017100de155828f0ac6136c02c803700ae337413a84fb00fa0114121803903f203aa022c4db0ee61df40438774806f158c6c284db00b20aac00a84a3064a0a3c26281a100ee0d0430b8b5d008e00dc1218313061e1dcc3be82e106aa15dc29c8b710ee900de2b182ab09b601646c2828f034201dc29f8354806700cc5bc84fd075633fa019c27102820ccc5f483dd176a02cc6868419060a1a3a004c2ab006600dc1928015008a00240fd819508d60f8424c869708c20cca004c045006e361400a802b117210ec19f8a550012115c1464045806600dc19280150ac6131428380450cb2185c30c8b5d0c7a0f02022c8b901f62302019c2ab117e00dc19280150ac6131446884a3095a187c2f08033119210dc2904033802a23442518037064a158c26284ad0c2e188c45f833f098606ac1fa85010db2236c28f84dd0c3e1784022803307c210ec5ab4045802a22fc19f8563098a012421d8376806723440198185031e07ac13887d080671ac40c38d85002a2344251828f0056158c262825d06aa221c0f285a306260c3c0d4803302920bc42534037802a0aac01b88bf11a2011446480e3009f062c45a404581ba22a40c58baf116900de01b802b0556005407d8045009d01562b28c090afa31fa027c5651182061c0718737115e0b74219867a808b005428382ab0a3e158c079808d05361374170832b185a0ecc3e240378556147c00a856309ba22e407982e1185a098c3e34015802a00dc022802b0ac613140278dc700b601544a6896112b61ffc4b6843702820fac0ac84850c1a316c1d9893a80ab158c262802b008a005401b804f1b8e016c034806700aa1fdc4a28c2d05c20202033c94b0ffa11b421b81410d6a30b202ac563098a011400a8037009e371c015805b00d2157c03383eb01fe0152033c5630382011426282fd059e027c61682e100ce0fac26c8501010225242d188f2810310dc13540698382157c17e8943129e1fd44ac8c2d05c201a416780b100ce0bc4040895680d3159432e85fb19c60ecc05f405b85b6016c2b280690422253a034c56505b6157c10a894512be11b4142405b85b6083c4a6896112b6016c0c7843700d224645d7893a809f01140158563009e0314262821511960aa43d2404f802a01142af80830f461eb43d08779009e0b3c204404f8106158c00a87a30f5a1d4c3d08087017211b4022828f098a0bf43c1806d0f52040c02786b70425021e2368c3f19ba0564170833481070054022828f0056158c26280831176235c46588c30f9a11b40c68087110601b44698c591af2)) (q (ReplayFast.packedGroup 6 0x4e009801b0006005c0058011000a01940c881710e1a1b2401489af06be2b32009c00b000d002600d800b0022001414a8297006a00242b183cb09220cc435282cb00c6089c101807480130a5414b8035001600441fb8343008200240a380130ade1e4c045802e8037064400880651a96002c0108179000e111a00bc295052e00d4064800b00220d8400283491466372404e808b01360094020865100be2ec40c081d70076151c11380230ade0af420884570402005a005c01b09060a5a004c2950022002c004401b852e00442b08027052a00d4002819102f2110c0108d99003a352c0a280430036362c0c08030802f000c0088005051e1df43b680170eea0c0c3b8401b888a117c019845f088a006a019c0050ac62c0426e4031827a0b14030402f97a60d0c06d851d0a8500ae0148acd15a60d7c4d7402980520d641ab89b2805326b41b88ad0804f0014013400b800a002a011c00501cd008600882970126366200fc33300722f7c23084fd063100760018775055e1e2a00ac36500070ac4001400b85ea362c02f4009852a028416240038002015c0088003003e07040048cc50876009a004c011003e070401e8433004e0a5a001c001007e00040048565003a070405b8015001612ac15c81c1001600f400184c51126224425183990aaa2222005c459023e2c0415c889311221cb400587c0803f0ae4446401d8a3e070426e8002802b0ae44474013844e0602005c2df00910026008800180120aac00a801309b6007428b81a5001611ec00f805117ea0004011802901d2008443887bd103e0cfc0fb8a8703060822014c85310b21edc05e88168047312c1dd8c408043002c00e8015002611ec6e3844708da0084011866d1a0a2e7a011c00b08da004c00482ab002a136c68a861318ea268441c4021801611b400480e90556007400a8013003e000426d8d151a4e19a430182d2803b004c00482ab002a136c68a800b055e20a4411882f01d211b419f842d0c0a181c314866d104e2e7c26484a301dd0056005800905560abc00a882d104e20bc26883eb004620a200ac00b00120aac00a886f0066215c23680e910d200ac21784c901ba0cfc173883d085a000430183c90c1e0554394401580120aac00a886510d6214407d800a802b008400e800b00120aac00983eb002a00bc018887110b200a406e800115c220fa018c55b005610bc011885308da01fc1168c98805f211c42680238a0e023c6ad401d80420024155800b003a00040148023179a11b4429402990e208dc42c402180120aac1c0401d8056002c23d801d08ce111a00ec00905560f24005847b07d60fdc00e885310b20494419401d80120aac1e4802b001611ec074844700520c8c551833f10e2025441c4013801611ec00482ab00b201c4015842f0026007405c83eb088e1d7423380e9005203843b084d10ed2159423683ff000216cc611875907ee1d340d08c7b14f2086c297401d80b2004c00482ab00161d841c1876301ba18c43ac401380120aac02c80130ec2002415580590ec6002c22d875901ba0e0a009c05900120aac382800b0026000400e80b9008a184417b80d90ec5007600482ab00b21d8400482ab00b21d8c00980010e0a002c26480c10eb61d7406e82cc8027016400482ab0e0a0e5c02c80090556002c05c83eb008a184417b8763099a14a4283876880170024155805900161d8c00482ab00960164005875d00e200ac222875b080210bc074833f0856180430285f50c5231f46a887050eb2118c1e4800117f61b6405c400b80160024155804b055e136c0098021105a209c411843b067e03a400e818b104100762228745003a2a92010c021005e002415586b9009500be00482ab009600ac222800b0026136c262802f10d221444228375106d00be00482ab0096111421780130016136c251802f00622104419806b0fa900c60c58031106100be4258857011220f2010c0090556012c01584450016004c26d84c5000212a42b3831d006e00bc435886910a22114010833f08020a74324402f805e00cc425827310ad00be011885905122132011c0f3011e0b8431d830f04b602ba009c00b00120aac15780131051005662d832b04150026004804d056a224c00180138ac20052004c04d056a004c00180090046000c6a2888d1116136c44b818b1121008e001844508be00ac44c8d45111a136c20b889701322242009c04d00260b74066811b056a157c00184c5005e35146a0817109b6057444b889108860fac02280530c1a195c0c78c5b12e61f0444586fb07ed004e02680130046000c00482b518961cb2011c013009a0ad4001802309b600bc39688971122223414f843b111200c619482651af6032a017c003009a00262b080088047000c02c802e8027013400180590026008c017c0710e0e2ee4231856f0a761372011c02311a20ad444c800309b623740048445009e22fa011c00309b60ad42af84c50062128c01788970046074c45e844511660344195806e8063224439b8169189e118c1b382330add00be28380f3016a0b842b98143005e21e434e86a1111a0bac0cd829b0122161c317402f985a313c388829b0e65004e02682b5000600bc26d80311192223c46388c1002603cc11689068063000c01784db009a0ad4221803110f2225c4488899059e0942018c00309b6) (q (ReplayFast.packedGroup 3 0x3f419d82af0ee60e543be400f801600140078379071a299a007c00b000e004419780a9022e04bc0b8400980220022003c00b0022001c004c00905e9003600b835b0d0e00b2003c297000e0a540cc80051b6a003c2228191022e00345b0807b003e000c00a4007852a001412b80f1000e005e05489cb0031001e14a800504ae03c4003800e802b0c5c07640078ac2001a007c005004e0cbc2db800e802736d414c400b8012004400280148013001414b8bc7052e004400980091b3202ec0214009802e002400d800b00420f2c5b0814a8043006c0018011000a1c3200bc009002e002c052802b074a0e8c2b740098012) (ReplayFast.packedGroup 1 0x20024001800b000a36d4006801280070044001800b000e001400e800f01f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18848 : (runProg 6 (evenMask 217) (s18848,get4 s18848 0) p18848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h94 h100 h109 h114 h123 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u127 := (R u124 (R u123 (R u121 Z3045 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3046 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3047 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3048 121) 123) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s18848 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5313 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1058,Z6881,Z1058,Z1058⟩,(R u57 Z2086 57),Z3718⟩,⟨⟨(R u7 Z317 7),(R (R Z5425 u91 91) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1232,Z7225,Z1232,Z1232⟩,(R (R Z2477 u46 46) u64 64),(R Z4154 u107 107)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z5580 u115 115) u127 127),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1611 28),Z7624,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2825,(R Z4718 u127 127)⟩,⟨⟨(R u65 Z843 65),Z6731,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u109 Z1902 109),Z3341,Z5108⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5342,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1101 u54 54),Z6900,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2198,Z3783⟩,⟨⟨Z334,(R (R Z5458 u91 91) u114 114),Z334,Z334⟩,⟨(R u28 Z1346 28),Z7270,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2506 u128 128),(R Z4319 u91 91)⟩,⟨⟨(R Z676 u46 46),(R Z5758 u107 107),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1698 65),Z7780,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2884,(R Z4943 u107 107)⟩,⟨⟨(R Z912 u114 114),Z6761,(R Z912 u114 114),(R Z912 u114 114)⟩,Z1960,Z3503,(R (R Z5160 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5373 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z7051,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u36 (R u12 Z2257 12) 36),Z3829⟩,⟨⟨(R u65 Z415 65),(R (R Z5488 u91 91) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1469,Z7456,Z1469,Z1469⟩,(R Z2635 u59 59),(R Z4434 u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z5787 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z7824,Z1791,Z1791⟩,(R Z2925 u128 128),(R Z5015 u114 114)⟩,⟨⟨Z970,Z6809,Z970,Z970⟩,(R u7 Z1987 7),Z3569,(R Z5209 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5400,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,Z7172,Z1203,Z1203⟩,(R u126 Z2388 126),Z3879⟩,⟨⟨(R Z488 u76 76),(R Z5512 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,Z7547,Z1553,Z1553⟩,(R Z2741 u54 54),(R Z4610 u107 107)⟩,⟨⟨Z788,(R (R (R Z5856 u114 114) u115 115) u127 127),Z788,Z788⟩,(R u36 Z1829 36),(R u124 (R u123 Z3105 123) 124),(R Z5082 u114 114)⟩,⟨⟨Z1006,Z6856,Z1006,Z1006⟩,Z2030,Z3658,(R Z5242 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5318 u91 91) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,Z6887,Z1073,Z1073⟩,(R Z2159 u46 46),Z3756⟩,⟨⟨(R u71 Z321 71),(R Z5432 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),Z7239,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2484,(R Z4235 u115 115)⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5624 u107 107) u127 127),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1623 28),Z7652,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2833,Z4908⟩,⟨⟨Z875,Z6740,Z875,Z875⟩,(R u109 Z1914 109),Z3384,(R Z5118 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5347 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z6955,Z1114,Z1114⟩,(R Z2212 u59 59),Z3789⟩,⟨⟨(R u7 Z344 7),(R (R Z5463 u91 91) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1396 28),Z7276,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u57 Z2518 57),(R (R Z4333 u91 91) u107 107)⟩,⟨⟨Z683,Z5770,Z683,Z683⟩,⟨(R u36 Z1724 36),Z7790,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2899 u54 54) u64 64),Z4949⟩,⟨⟨(R Z916 u114 114),Z6784,(R Z916 u114 114),(R Z916 u114 114)⟩,Z1966,Z3527,(R Z5183 u115 115)⟩⟩,⟨⟨⟨Z141,Z5378,Z141,Z141⟩,⟨(R u71 Z1161 71),Z7145,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u109 Z2330 109),Z3839⟩,⟨⟨Z440,(R (R Z5493 u91 91) u127 127),Z440,Z440⟩,⟨(R (R Z1497 u94 94) u125 125),Z7461,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u36 Z2669 36),(R Z4451 u115 115)⟩,⟨⟨(R u71 Z739 71),(R (R Z5807 u107 107) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z7828,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,(R Z2930 u128 128),(R Z5037 u115 115)⟩,⟨⟨(R u28 Z975 28),Z6815,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1996 7),Z3594,(R Z5215 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5405 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1209,Z7194,Z1209,Z1209⟩,(R u126 Z2394 126),Z3883⟩,⟨⟨(R u12 Z503 12),Z5517,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1566,Z7564,Z1566,Z1566⟩,Z2761,(R Z4655 u115 115)⟩,⟨⟨Z800,(R Z5863 u115 115),Z800,Z800⟩,(R u36 Z1833 36),(R u62 (R u57 Z3131 57) 62),(R Z5087 u127 127)⟩,⟨⟨Z1015,Z6864,Z1015,Z1015⟩,Z2044,Z3674,(R Z5263 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5323 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z6892,Z1077,Z1077⟩,Z2175,Z3761⟩,⟨⟨(R u71 Z326 71),(R (R Z5437 u91 91) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1299 28),Z7259,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2491,(R Z4295 u115 115)⟩,⟨⟨(R u109 Z629 109),(R (R Z5642 u114 114) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7714,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2854,(R Z4922 u91 91)⟩,⟨⟨Z883,Z6746,Z883,Z883⟩,Z1937,Z3451,Z5124⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5363,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u94 94),Z7020,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2243,Z3805⟩,⟨⟨(R u71 Z364 71),(R (R Z5468 u91 91) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z7285,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,Z2584,(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R Z701 u94 94),(R Z5775 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,Z7799,Z1756,Z1756⟩,Z2907,(R Z4956 u91 91)⟩,⟨⟨Z940,Z6789,Z940,Z940⟩,Z1972,Z3545,(R Z5191 u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5384 u107 107) u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1169 71),Z7150,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u109 Z2345 109) u125 125),Z3866⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5498 u91 91) u114 114) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u62 Z1509 62),Z7472,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u36 Z2678 36),(R Z4570 u115 115)⟩,⟨⟨(R u71 Z746 71),(R Z5839 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1821 36),Z7844,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u57 Z2944 57),Z5060⟩,⟨⟨(R u28 Z984 28),Z6835,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u71 Z2012 71),Z3613,(R (R Z5221 u91 91) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z5411 u115 115) u127 127),Z269,Z269⟩,⟨Z1219,Z7199,Z1219,Z1219⟩,Z2411,Z4058⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5550 u127 127),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1581,Z7598,Z1581,Z1581⟩,(R (R Z2771 u113 113) u125 125),(R (R Z4675 u114 114) u115 115)⟩,⟨⟨(R Z807 u76 76),Z6031,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u36 Z1837 36),Z3231,(R Z5092 u91 91)⟩,⟨⟨(R Z1021 u92 92),Z6868,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2058,Z3689,(R (R Z5280 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5333,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z6896,Z1082,Z1082⟩,(R (R Z2185 u105 105) u122 122),Z3776⟩,⟨⟨(R u71 Z330 71),(R (R Z5442 u91 91) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z7264,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,(R Z2501 u128 128),Z4300⟩,⟨⟨Z646,(R (R Z5746 u115 115) u127 127),Z646,Z646⟩,⟨(R u1 Z1666 1),Z7771,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2874 u115 115),(R Z4937 u91 91)⟩,⟨⟨Z895,Z6756,Z895,Z895⟩,Z1951,Z3489,(R Z5148 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5368 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z7045,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u12 Z2249 12),Z3823⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z7435,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2620,(R Z4354 u91 91)⟩,⟨⟨Z705,(R Z5780 u115 115),Z705,Z705⟩,⟨(R (R Z1762 u100 100) u114 114),Z7813,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2916,(R (R Z4961 u91 91) u115 115)⟩,⟨⟨(R Z966 u115 115),Z6799,(R Z966 u115 115),(R Z966 u115 115)⟩,Z1976,Z3563,(R Z5203 u115 115)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5389 u107 107) u127 127),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u71 Z1175 71),Z7163,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 (R u109 Z2380 109) 126),Z3875⟩,⟨⟨Z483,(R Z5503 u91 91),Z483,Z483⟩,⟨(R u62 Z1516 62),Z7508,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2688 u60 60),(R Z4594 u107 107)⟩,⟨⟨Z758,(R Z5844 u115 115),Z758,Z758⟩,(R u36 Z1825 36),(R (R u57 Z2948 57) u59 59),Z5077⟩,⟨⟨(R u28 Z990 28),Z6851,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u71 Z2019 71),Z3620,Z5231⟩⟩,⟨⟨⟨Z294,(R Z5418 u91 91),Z294,Z294⟩,⟨Z1226,Z7210,Z1226,Z1226⟩,(R (R Z2452 u107 107) u127 127),Z4126⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5572 u114 114) u115 115),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R Z1604 u91 91) u127 127),Z7608,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u126 Z2812 126),(R Z4695 u115 115)⟩,⟨⟨(R u1 Z814 1),Z6585,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z1844 36),Z3319,(R (R Z5097 u91 91) u115 115)⟩,⟨⟨Z1044,Z6876,Z1044,Z1044⟩,(R Z2078 u100 100),Z3712,(R Z5300 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5314 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,Z6884,Z1067,Z1067⟩,Z2136,Z3719⟩,⟨⟨(R u71 Z318 71),(R (R Z5426 u91 91) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1233,Z7227,Z1233,Z1233⟩,(R Z2479 u64 64),Z4162⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5583 u127 127),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1612 28),Z7627,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2826,(R Z4726 u127 127)⟩,⟨⟨(R u65 Z849 65),Z6733,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1903,Z3373,(R Z5110 u115 115)⟩⟩,⟨⟨⟨Z35,(R Z5343 u107 107),Z35,Z35⟩,⟨Z1103,Z6903,Z1103,Z1103⟩,Z2200,Z3784⟩,⟨⟨(R u7 Z337 7),(R (R Z5459 u91 91) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),Z7273,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u57 Z2509 57),(R Z4320 u91 91)⟩,⟨⟨(R Z677 u46 46),(R (R Z5760 u107 107) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7781,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2885,(R Z4946 u114 114)⟩,⟨⟨(R Z913 u114 114),Z6762,(R Z913 u114 114),(R Z913 u114 114)⟩,Z1961,Z3505,(R Z5173 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),Z7073,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u36 (R u12 Z2260 12) 36),Z3830⟩,⟨⟨(R u65 Z418 65),(R (R Z5489 u91 91) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1470,Z7457,Z1470,Z1470⟩,(R Z2637 u59 59),Z4441⟩,⟨⟨(R u7 Z725 7),(R (R Z5797 u107 107) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7825,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R Z2926 u128 128),(R Z5016 u115 115)⟩,⟨⟨Z971,Z6810,Z971,Z971⟩,(R u7 Z1992 7),Z3570,(R Z5211 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5402 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1204,Z7184,Z1204,Z1204⟩,(R u126 Z2390 126),Z3880⟩,⟨⟨(R Z489 u76 76),Z5514,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1554,Z7548,Z1554,Z1554⟩,(R Z2743 u54 54),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨Z794,(R Z5857 u114 114),Z794,Z794⟩,(R u36 Z1830 36),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R Z5083 u115 115)⟩,⟨⟨Z1008,Z6858,Z1008,Z1008⟩,(R u36 Z2036 36),Z3661,Z5243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5320 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,Z6888,Z1074,Z1074⟩,Z2160,Z3758⟩,⟨⟨(R u71 Z322 71),(R Z5433 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),Z7244,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2485,(R Z4254 u91 91)⟩,⟨⟨Z599,(R (R Z5638 u114 114) u115 115),Z599,Z599⟩,⟨(R Z1630 u64 64),Z7656,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2834,Z4911⟩,⟨⟨Z877,Z6741,Z877,Z877⟩,Z1920,Z3385,Z5120⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5348,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,Z6978,Z1115,Z1115⟩,(R Z2213 u59 59),Z3800⟩,⟨⟨(R u71 Z361 71),(R (R Z5464 u91 91) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z7277,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,Z2576,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z689,Z5771,Z689,Z689⟩,⟨(R u36 Z1726 36),Z7793,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2900 u54 54) u64 64),(R Z4951 u127 127)⟩,⟨⟨Z917,Z6785,Z917,Z917⟩,Z1968,Z3530,(R Z5184 u115 115)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z5379,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u71 Z1163 71),Z7147,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u109 Z2336 109),Z3840⟩,⟨⟨(R u12 Z444 12),(R (R (R Z5494 u91 91) u114 114) u115 115),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7466,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2670,Z4457⟩,⟨⟨(R u71 Z740 71),(R (R Z5808 u107 107) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1817 u107 107) u115 115),Z7829,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u57 Z2936 57),(R (R Z5050 u115 115) u127 127)⟩,⟨⟨(R u28 Z978 28),Z6816,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u7 Z1997 7),Z3609,(R (R Z5216 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5407 u114 114) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,Z7195,Z1212,Z1212⟩,Z2401,Z3884⟩,⟨⟨Z519,Z5518,Z519,Z519⟩,⟨Z1568,Z7584,Z1568,Z1568⟩,(R (R Z2766 u113 113) u125 125),Z4662⟩,⟨⟨Z804,(R (R Z5865 u115 115) u127 127),Z804,Z804⟩,(R u36 Z1834 36),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z5088 u91 91)⟩,⟨⟨(R Z1017 u92 92),Z6865,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u36 Z2047 36),Z3675,(R Z5268 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5324 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1078,Z6893,Z1078,Z1078⟩,Z2177,Z3762⟩,⟨⟨(R u71 Z327 71),(R (R Z5438 u91 91) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1313,Z7260,Z1313,Z1313⟩,Z2493,Z4297⟩,⟨⟨(R u109 Z632 109),(R Z5644 u115 115),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7716,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2855,Z4923⟩,⟨⟨Z885,Z6749,Z885,Z885⟩,(R Z1946 u46 46),Z3454,(R Z5126 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5364 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),Z7023,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u36 Z2244 36),Z3806⟩,⟨⟨(R u71 Z365 71),(R Z5470 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1405 28),Z7292,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R Z2585 u54 54),(R (R Z4349 u91 91) u115 115)⟩,⟨⟨(R Z702 u94 94),(R Z5776 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7801,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2910,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨Z941,Z6791,Z941,Z941⟩,Z1973,Z3546,(R Z5193 u91 91)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5385 u107 107) u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u71 Z1171 71),Z7153,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3868⟩,⟨⟨Z459,(R (R Z5499 u91 91) u115 115),Z459,Z459⟩,⟨(R u62 Z1510 62),Z7481,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2679,(R Z4571 u115 115)⟩,⟨⟨(R u71 Z748 71),(R Z5840 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1822 36),Z7847,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z2945 57),(R Z5068 u115 115)⟩,⟨⟨(R u28 Z985 28),Z6837,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u71 Z2013 71),Z3614,Z5222⟩⟩,⟨⟨⟨Z270,Z5412,Z270,Z270⟩,⟨Z1221,Z7200,Z1221,Z1221⟩,Z2420,Z4060⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5554 u107 107) u115 115),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1582,Z7601,Z1582,Z1582⟩,(R u126 Z2800 126),(R Z4678 u114 114)⟩,⟨⟨Z808,Z6331,Z808,Z808⟩,(R u36 Z1838 36),(R (R Z3232 u59 59) u64 64),(R (R Z5093 u91 91) u107 107)⟩,⟨⟨(R Z1022 u92 92),Z6870,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2070,Z3707,(R Z5292 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5335 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,Z6897,Z1087,Z1087⟩,(R (R Z2186 u105 105) u122 122),Z3778⟩,⟨⟨(R u71 Z331 71),(R Z5454 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7265,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R Z2503 u128 128),(R Z4310 u127 127)⟩,⟨⟨Z652,(R Z5754 u107 107),Z652,Z652⟩,⟨(R u1 Z1672 1),Z7774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2876 u115 115) u127 127),Z4938⟩,⟨⟨Z901,Z6757,Z901,Z901⟩,Z1953,Z3491,Z5150⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5369,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z7046,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u36 (R u12 Z2251 12) 36),Z3826⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5476 u91 91) u107 107) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1447,Z7440,Z1447,Z1447⟩,Z2623,(R Z4358 u91 91)⟩,⟨⟨(R u7 Z713 7),(R (R Z5782 u115 115) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u114 114),Z7817,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2917,(R Z4963 u91 91)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z6801,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,(R u7 Z1981 7),Z3564,Z5204⟩⟩,⟨⟨⟨Z194,(R Z5397 u114 114),Z194,Z194⟩,⟨Z1182,Z7165,Z1182,Z1182⟩,(R u126 (R u109 Z2382 109) 126),Z3876⟩,⟨⟨Z485,(R (R Z5505 u91 91) u127 127),Z485,Z485⟩,⟨(R u62 Z1518 62),Z7518,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u124 Z2710 124),(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u12 Z770 12),(R (R Z5846 u115 115) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u36 Z1826 36),(R u62 (R u57 Z2970 57) 62),Z5078⟩,⟨⟨Z999,Z6852,Z999,Z999⟩,(R u71 Z2021 71),Z3649,Z5232⟩⟩,⟨⟨⟨Z295,(R Z5421 u91 91),Z295,Z295⟩,⟨Z1229,Z7219,Z1229,Z1229⟩,Z2454,(R Z4130 u91 91)⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5574 u114 114),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1605 u91 91) u127 127),Z7614,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u126 Z2813 126),(R Z4699 u115 115)⟩,⟨⟨(R u1 Z817 1),Z6587,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1893 u45 45),Z3326,(R Z5099 u91 91)⟩,⟨⟨Z1046,Z6878,Z1046,Z1046⟩,(R Z2079 u100 100),Z3713,(R Z5303 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5316 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,Z6885,Z1070,Z1070⟩,Z2145,Z3721⟩,⟨⟨(R u71 Z319 71),(R Z5428 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1234,Z7229,Z1234,Z1234⟩,(R (R Z2480 u46 46) u64 64),(R Z4166 u114 114)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5610,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1614,Z7630,Z1614,Z1614⟩,Z2827,Z4905⟩,⟨⟨Z864,Z6735,Z864,Z864⟩,(R u109 Z1905 109),Z3375,(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5345,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,Z6905,Z1106,Z1106⟩,Z2207,Z3786⟩,⟨⟨(R u7 Z338 7),(R Z5460 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),Z7274,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 Z2512 57),(R Z4326 u91 91)⟩,⟨⟨(R Z678 u46 46),(R Z5768 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1712,Z7787,Z1712,Z1712⟩,Z2888,(R Z4947 u115 115)⟩,⟨⟨(R Z914 u114 114),Z6763,(R Z914 u114 114),(R Z914 u114 114)⟩,Z1962,Z3506,(R (R Z5178 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5376 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z7091,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u124 Z2280 124),Z3831⟩,⟨⟨(R u65 Z424 65),(R Z5490 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7459,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2666,Z4442⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7826,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R Z2928 u128 128),(R Z5020 u127 127)⟩,⟨⟨(R u28 Z972 28),Z6811,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u7 Z1993 7),Z3589,(R Z5212 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5403 u114 114) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1205,Z7189,Z1205,Z1205⟩,(R u126 Z2391 126),Z3881⟩,⟨⟨(R Z490 u76 76),(R Z5515 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1557,Z7550,Z1557,Z1557⟩,(R Z2744 u54 54),(R Z4650 u114 114)⟩,⟨⟨Z798,(R (R Z5859 u114 114) u127 127),Z798,Z798⟩,(R u36 Z1831 36),(R u62 (R u57 Z3125 57) 62),Z5084⟩,⟨⟨Z1009,Z6859,Z1009,Z1009⟩,(R u36 Z2041 36),Z3663,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5321 u91 91) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,Z6889,Z1075,Z1075⟩,(R Z2161 u46 46),Z3759⟩,⟨⟨(R u71 Z324 71),(R (R Z5434 u91 91) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),Z7257,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2487,Z4274⟩,⟨⟨Z626,(R Z5639 u114 114),Z626,Z626⟩,⟨(R (R Z1653 u92 92) u94 94),Z7659,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2836,Z4914⟩,⟨⟨Z879,Z6743,Z879,Z879⟩,Z1924,Z3388,(R Z5121 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5349,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,Z6988,Z1118,Z1118⟩,(R Z2214 u59 59),Z3801⟩,⟨⟨(R u71 Z362 71),(R Z5466 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1399 28),Z7283,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R Z2581 u54 54),(R (R Z4335 u91 91) u107 107)⟩,⟨⟨Z691,(R Z5773 u127 127),Z691,Z691⟩,⟨Z1729,Z7796,Z1729,Z1729⟩,(R (R Z2902 u54 54) u64 64),(R Z4953 u91 91)⟩,⟨⟨Z926,Z6786,Z926,Z926⟩,Z1969,Z3531,(R (R Z5186 u115 115) u127 127)⟩⟩,⟨⟨⟨Z179,(R Z5381 u127 127),Z179,Z179⟩,⟨(R u71 Z1165 71),Z7148,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3854⟩,⟨⟨(R u12 Z452 12),(R (R Z5495 u91 91) u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u62 Z1504 62),Z7469,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u36 Z2672 36),(R Z4535 u115 115)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5810 u107 107) u115 115) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1819 36),Z7830,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z2942 57),Z5057⟩,⟨⟨(R u28 Z979 28),Z6817,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u71 Z2007 71),Z3610,(R (R Z5217 u91 91) u115 115)⟩⟩,⟨⟨⟨Z247,(R Z5408 u115 115),Z247,Z247⟩,⟨Z1213,Z7197,Z1213,Z1213⟩,Z2407,Z3885⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5544,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1574,Z7585,Z1574,Z1574⟩,(R (R Z2767 u113 113) u125 125),(R Z4670 u127 127)⟩,⟨⟨(R Z805 u76 76),(R (R Z5867 u115 115) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u36 Z1835 36),(R u126 Z3207 126),(R Z5089 u91 91)⟩,⟨⟨(R Z1018 u92 92),Z6866,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u36 Z2049 36),Z3677,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5326 u91 91) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z6894,Z1079,Z1079⟩,Z2180,Z3763⟩,⟨⟨(R u71 Z328 71),(R Z5439 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z7261,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,Z2495,Z4298⟩,⟨⟨(R u109 Z635 109),(R (R Z5646 u115 115) u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1659,Z7723,Z1659,Z1659⟩,(R (R Z2872 u115 115) u127 127),(R Z4928 u107 107)⟩,⟨⟨Z887,Z6751,Z887,Z887⟩,(R (R Z1948 u46 46) u54 54),Z3456,Z5138⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5366,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u94 94),Z7038,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u12 Z2246 12),Z3808⟩,⟨⟨(R u71 Z366 71),(R (R Z5472 u91 91) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z7419,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,(R Z2586 u54 54),(R (R Z4350 u91 91) u115 115)⟩,⟨⟨(R Z703 u94 94),(R (R Z5778 u114 114) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1760 u100 100),Z7808,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2911,(R Z4959 u91 91)⟩,⟨⟨Z942,Z6793,Z942,Z942⟩,Z1974,Z3547,Z5194⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5386 u107 107),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u71 Z1172 71),Z7154,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3873⟩,⟨⟨Z472,(R (R Z5500 u91 91) u115 115),Z472,Z472⟩,⟨(R u62 Z1513 62),Z7488,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u36 Z2682 36),Z4578⟩,⟨⟨(R u71 Z749 71),(R (R Z5842 u114 114) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1823 36),Z7852,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u57 Z2946 57),(R Z5073 u91 91)⟩,⟨⟨(R u28 Z987 28),Z6848,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2016 71),Z3615,(R Z5229 u114 114)⟩⟩,⟨⟨⟨Z288,(R Z5414 u127 127),Z288,Z288⟩,⟨Z1223,Z7203,Z1223,Z1223⟩,(R u109 Z2429 109),Z4082⟩,⟨⟨(R u12 Z547 12),(R (R Z5558 u107 107) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1601 u91 91) u127 127),Z7603,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u126 Z2806 126),(R Z4682 u114 114)⟩,⟨⟨(R Z809 u76 76),Z6457,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u36 Z1839 36),(R (R Z3233 u59 59) u64 64),(R Z5095 u91 91)⟩,⟨⟨Z1023,Z6874,Z1023,Z1023⟩,Z2076,Z3708,(R Z5293 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5336,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z6898,Z1088,Z1088⟩,(R (R Z2187 u105 105) u122 122),Z3780⟩,⟨⟨(R u71 Z332 71),(R (R Z5455 u91 91) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1342 28),Z7267,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R Z2504 u128 128),(R Z4317 u91 91)⟩,⟨⟨(R Z674 u46 46),(R (R Z5755 u107 107) u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1689 65),Z7777,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2877 u115 115) u127 127),Z4939⟩,⟨⟨Z904,Z6759,Z904,Z904⟩,Z1955,Z3500,(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5370,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z7048,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u36 Z2253 36),Z3827⟩,⟨⟨(R u71 Z370 71),(R (R Z5478 u91 91) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1449,Z7454,Z1449,Z1449⟩,Z2632,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u7 Z716 7),Z5783,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z7822,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2920,(R (R Z4965 u91 91) u127 127)⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z6802,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,(R u7 Z1984 7),Z3566,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5398 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1195,Z7167,Z1195,Z1195⟩,(R u126 (R u109 Z2384 109) 126),Z3877⟩,⟨⟨Z486,(R (R Z5507 u91 91) u127 127),Z486,Z486⟩,⟨(R u62 Z1519 62),Z7535,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R u12 Z771 12),(R (R Z5853 u114 114) u115 115),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u36 Z1827 36),(R u62 (R u57 Z2971 57) 62),(R Z5079 u107 107)⟩,⟨⟨Z1000,Z6854,Z1000,Z1000⟩,(R u71 Z2022 71),Z3653,(R Z5234 u127 127)⟩⟩,⟨⟨⟨Z296,(R (R Z5422 u91 91) u107 107),Z296,Z296⟩,⟨Z1230,Z7220,Z1230,Z1230⟩,Z2463,Z4146⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5576 u114 114) u127 127),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1606,Z7615,Z1606,Z1606⟩,(R u126 Z2818 126),(R (R Z4706 u115 115) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6713,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u109 Z1899 109),Z3331,(R (R Z5101 u91 91) u127 127)⟩,⟨⟨Z1049,Z6879,Z1049,Z1049⟩,(R Z2081 u100 100),Z3715,(R Z5304 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5317 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,Z6886,Z1072,Z1072⟩,(R Z2157 u46 46),Z3722⟩,⟨⟨(R u71 Z320 71),(R (R Z5430 u91 91) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z7231,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2481,(R Z4170 u115 115)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5616 u127 127),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1617 28),Z7639,(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2830,(R Z4906 u91 91)⟩,⟨⟨Z871,Z6739,Z871,Z871⟩,(R u109 Z1911 109),Z3382,Z5117⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5346 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,Z6906,Z1109,Z1109⟩,(R Z2210 u59 59),Z3787⟩,⟨⟨(R u7 Z342 7),(R Z5461 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1395 28),Z7275,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u57 Z2515 57),(R Z4330 u91 91)⟩,⟨⟨Z679,(R Z5769 u115 115),Z679,Z679⟩,⟨(R u36 Z1723 36),Z7789,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2897,Z4948⟩,⟨⟨(R Z915 u114 114),Z6775,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1965,Z3519,(R Z5180 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5377 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),Z7124,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3833⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5491 u91 91),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7460,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2667,(R Z4450 u115 115)⟩,⟨⟨(R u71 Z736 71),(R (R Z5804 u107 107) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7827,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,(R Z2929 u128 128),(R (R Z5024 u107 107) u115 115)⟩,⟨⟨Z973,Z6814,Z973,Z973⟩,(R u7 Z1995 7),Z3591,(R (R Z5213 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5404 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1207,Z7193,Z1207,Z1207⟩,(R u126 Z2393 126),Z3882⟩,⟨⟨(R Z492 u76 76),(R Z5516 u115 115),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1560,Z7557,Z1560,Z1560⟩,Z2755,(R Z4654 u115 115)⟩,⟨⟨Z799,(R (R Z5861 u114 114) u127 127),Z799,Z799⟩,(R u36 Z1832 36),(R u62 (R u57 Z3129 57) 62),Z5085⟩,⟨⟨Z1012,Z6861,Z1012,Z1012⟩,(R u36 Z2042 36),Z3671,(R Z5246 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5322 u91 91) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z6890,Z1076,Z1076⟩,(R Z2162 u46 46),Z3760⟩,⟨⟨(R u71 Z325 71),(R Z5436 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,Z7258,Z1288,Z1288⟩,Z2489,(R Z4278 u107 107)⟩,⟨⟨Z628,(R Z5640 u114 114),Z628,Z628⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7701,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2843,Z4921⟩,⟨⟨Z882,Z6744,Z882,Z882⟩,Z1925,Z3427,(R Z5122 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5351 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u94 94),Z7008,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2242,Z3803⟩,⟨⟨(R u71 Z363 71),(R (R Z5467 u91 91) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z7284,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,(R Z2582 u54 54),(R Z4342 u91 91)⟩,⟨⟨(R Z699 u94 94),(R (R Z5774 u114 114) u115 115),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,Z7798,Z1743,Z1743⟩,(R (R Z2904 u54 54) u64 64),(R Z4955 u91 91)⟩,⟨⟨Z938,Z6788,Z938,Z938⟩,Z1971,Z3534,Z5187⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5383 u107 107),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1167 71),Z7149,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3861⟩,⟨⟨(R u12 Z453 12),(R (R Z5496 u91 91) u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u62 Z1507 62),Z7470,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u36 Z2676 36),Z4562⟩,⟨⟨(R u71 Z745 71),(R (R Z5838 u114 114) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1820 36),Z7831,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u57 Z2943 57),(R Z5058 u91 91)⟩,⟨⟨(R u28 Z981 28),Z6825,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u71 Z2010 71),Z3611,(R Z5219 u91 91)⟩⟩,⟨⟨⟨Z267,(R Z5409 u115 115),Z267,Z267⟩,⟨Z1215,Z7198,Z1215,Z1215⟩,Z2409,(R Z3955 u115 115)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5545 u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1578,Z7586,Z1578,Z1578⟩,(R (R Z2770 u113 113) u125 125),(R (R Z4674 u114 114) u115 115)⟩,⟨⟨(R Z806 u76 76),Z6029,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u36 Z1836 36),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5091 u91 91)⟩,⟨⟨(R Z1020 u92 92),Z6867,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2054,Z3679,(R Z5271 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5331 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1081,Z6895,Z1081,Z1081⟩,(R (R Z2183 u105 105) u122 122),Z3775⟩,⟨⟨(R u71 Z329 71),(R Z5440 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z7263,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,Z2498,Z4299⟩,⟨⟨(R u109 Z641 109),(R (R Z5738 u114 114) u115 115),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1663 1),Z7769,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2873 u115 115) u127 127),(R Z4932 u115 115)⟩,⟨⟨Z892,Z6755,Z892,Z892⟩,(R (R Z1949 u46 46) u54 54),Z3458,(R Z5142 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5367 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z7044,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u36 Z2247 36),Z3809⟩,⟨⟨(R u71 Z367 71),(R (R Z5474 u91 91) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z7421,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2619,(R (R Z4351 u91 91) u115 115)⟩,⟨⟨(R Z704 u94 94),(R Z5779 u115 115),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7810,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2914,(R (R Z4960 u91 91) u114 114)⟩,⟨⟨(R Z964 u91 91),Z6795,(R Z964 u91 91),(R Z964 u91 91)⟩,Z1975,Z3550,(R Z5199 u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5387 u107 107),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u71 Z1174 71),Z7156,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 (R u109 Z2377 109) 126),Z3874⟩,⟨⟨Z476,(R (R (R Z5502 u91 91) u115 115) u127 127),Z476,Z476⟩,⟨(R u62 Z1515 62),Z7490,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u36 Z2685 36),(R Z4586 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5843 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u36 Z1824 36),(R u57 Z2947 57),Z5075⟩,⟨⟨(R u28 Z988 28),Z6849,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u71 Z2018 71),Z3617,(R Z5230 u115 115)⟩⟩,⟨⟨⟨Z293,(R Z5416 u127 127),Z293,Z293⟩,⟨Z1225,Z7204,Z1225,Z1225⟩,(R u109 Z2431 109),(R Z4103 u115 115)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5566 u114 114),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R (R Z1602 u91 91) u127 127),Z7605,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R u126 Z2807 126),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R Z810 u76 76),Z6519,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u36 Z1842 36),(R (R Z3234 u59 59) u64 64),(R (R Z5096 u91 91) u114 114)⟩,⟨⟨Z1032,Z6875,Z1032,Z1032⟩,(R Z2077 u100 100),Z3710,(R (R Z5298 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5339 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u54 54),Z6899,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2194,Z3782⟩,⟨⟨(R u71 Z333 71),(R Z5457 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1343 28),Z7268,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R Z2505 u128 128),(R Z4318 u91 91)⟩,⟨⟨(R Z675 u46 46),(R (R Z5756 u107 107) u115 115),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),Z7778,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2878,Z4941⟩,⟨⟨Z907,Z6760,Z907,Z907⟩,Z1956,Z3501,(R Z5158 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5372 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z7049,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u12 Z2255 12),Z3828⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z7455,Z1461,Z1461⟩,(R Z2634 u59 59),(R Z4403 u115 115)⟩,⟨⟨(R u7 Z719 7),(R Z5785 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1773 36),Z7823,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2923,Z4987⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z6807,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,(R u7 Z1986 7),Z3568,(R Z5208 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5399,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,Z7169,Z1197,Z1197⟩,(R u126 Z2386 126),Z3878⟩,⟨⟨(R Z487 u76 76),Z5511,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u62 Z1520 62),Z7538,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2735,(R (R Z4603 u107 107) u115 115)⟩,⟨⟨(R u12 Z777 12),(R (R Z5854 u114 114) u115 115),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u36 Z1828 36),(R u62 (R u57 Z2972 57) 62),Z5081⟩,⟨⟨Z1002,Z6855,Z1002,Z1002⟩,(R u71 Z2023 71),Z3656,(R Z5241 u114 114)⟩⟩,⟨⟨⟨Z297,(R Z5424 u91 91),Z297,Z297⟩,⟨Z1231,Z7223,Z1231,Z1231⟩,(R (R Z2475 u46 46) u64 64),Z4150⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5578 u115 115),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1607 28),Z7623,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R Z2821 u114 114),(R (R Z4707 u115 115) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6717,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1900,Z3335,Z5102⟩,⟨⟨Z1056,Z6880,Z1056,Z1056⟩,(R Z2082 u100 100),Z3716,(R (R Z5306 u115 115) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18848 ok18848)
