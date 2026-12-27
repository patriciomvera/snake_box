import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s35784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 7969876236634862157862) (lf 90117)) (node (lf 15100813457) (lf 8855256896282189807644) (lf 15100813457) (lf 15100813457)) (node (lf 9371810785588751548574) (lf 963870383869182006) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15504007363) (lf 1103500669115629636) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 85770967351324) (lf 8560262142076933308496) (lf 352267)) (node (lf 2751766537) (lf 963870381587218472) (lf 2751766537) (lf 2751766537)) (node (lf 7047094341) (lf 1080969471739166784) (lf 7047094341) (lf 7047094341)) (node (lf 130307900137643) (lf 8191327221019652587528) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027202705) (lf 1080962875944468532) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 8264952087519248678956) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 1080990361923141732) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 8560036929110215540756) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008792731) (lf 1008923973604081750) (lf 102815008792731) (lf 102815008792731)) (node (lf 135801968320663) (lf 9371864822732938641460) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 1103490770423824406) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 6051252716781923729434) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138823) (lf 3359079) (lf 8560262121186212380714) (lf 1138823)) (node (lf 15235113123) (lf 8633995046589074866204) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 9371999931821271629878) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1103503968992739416) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552966797) (lf 98965106622504) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 105558753935400) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980291) (lf 1008923970718318676) (lf 13758980291) (lf 13758980291)) (node (lf 69826572574823) (lf 7674512144379207122956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 1053942377691824182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 9371810775139363586092) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 1103472077786349576) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 6125012669280108625942) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521223348365) (lf 128651921129578) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120705065) (lf 1008905279289163828) (lf 8120705065) (lf 8120705065)) (node (lf 794709) (lf 1103500666699710496) (lf 794709) (lf 794709)) (node (lf 3309867) (lf 6494019613846566944800) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 8560262124484747264048) (lf 1409392645)) (node (lf 98967120789636) (lf 1008892086491807772) (lf 98967120789636) (lf 98967120789636)) (node (lf 5704884293) (lf 1144016568390189114) (lf 5704884293) (lf 5704884293)) (node (lf 1908841) (lf 8559982879317617229832) (lf 1908841) (lf 1908841))) (node (node (lf 1433745) (lf 126453166161960) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 123151745450024) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 1080990361923141716) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856721) (lf 7969714092754625363980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777044239291965446) (lf 963875882702389312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282405043) (lf 8855491092258906521644) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 1103472078054785036) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 963856087935942684) (lf 6375858207) (lf 6375858207)) (node (lf 104466155389082) (lf 9371999930721760002100) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321375) (lf 1103486373450989606) (lf 15101321375) (lf 15101321375)) (node (lf 3178809) (lf 972865487824945184) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 936856482015215684) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 837768490630152232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 963883583311200390) (lf 8486466149786613104704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 8560081958509419560968) (lf 8121098345) (lf 8121098345))) (node (node (lf 5435957261) (lf 94567329103916) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907620) (lf 1080987063388209192) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 1035951066443448416) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7969876222341210996748) (lf 2023651) (lf 2023651))) (node (node (lf 14563942551) (lf 117657073008724) (lf 14563942551) (lf 14563942551)) (node (lf 1098977826827436180) (lf 837768494790950964) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631495) (lf 1103473178103300116) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 8560145016600784257046) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225564) (lf 7527082315773431414812) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691405471) (lf 9371810780636921724982) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510223393) (lf 1103490772168654896) (lf 6510223393) (lf 6510223393)) (node (lf 3162439) (lf 8560172045895129923620) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 8560262118987189125158) (lf 155659)) (node (lf 1335331) (lf 7527136358968959959068) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1008906380142968886) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 1103496271203270726) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1400971) (lf 1008892087766876188) (lf 1044957166723465310) (lf 1400971)) (node (lf 7046832169) (lf 1080963973643681832) (lf 7046832169) (lf 7046832169)) (node (lf 7046995977) (lf 1035940071327039564) (lf 7046995977) (lf 7046995977)) (node (lf 129758144315562) (lf 1044909887723470856) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 1812111379) (lf 1144013270459334708) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 8264961094718503436332) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 139646433427556) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114783959) (lf 7010555462912068419604) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550643867) (lf 1144031961552699403) (lf 12550643867) (lf 12550643867)) (node (lf 1107986125593821334) (lf 1035926877187506228) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901717) (lf 134700241633302) (lf 8120901717) (lf 8120901717)) (node (lf 3178789) (lf 6272640667264605274138) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3391851) (lf 8560145030894435418160) (lf 1204363)) (node (lf 55528357437477) (lf 1008892084881096732) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 8265006138411358617658) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 134705073471582) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046286980976582794) (lf 105562176487464) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082649251) (lf 1035933474257109032) (lf 102816082649251) (lf 102816082649251)) (node (lf 15772278987) (lf 117655797940308) (lf 15772278987) (lf 15772278987)) (node (lf 110621361578709332567638062) (lf 666609718046916620) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10537312403) (lf 100064887242806) (lf 10537312403) (lf 10537312403)) (node (lf 132503030833297) (lf 918828888695078956) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 1103486371437723656) (lf 14430134419) (lf 14430134419)) (node (lf 140204310257855) (lf 6125039690877872898070) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86321998758028) (lf 131949449314315) (lf 86321998758028) (lf 86321998758028)) (node (lf 1405189058732671016) (lf 1008905280631341108) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 696349) (lf 1103475378200330276) (lf 696349) (lf 696349)) (node (lf 3440941) (lf 8560081971703559094304) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 1044931877956026416) (lf 4630683653)) (node (lf 30239724216359) (lf 1035913684256079900) (lf 30239724216359) (lf 30239724216359)) (node (lf 13691822274) (lf 8855355995265201438784) (lf 13691822274) (lf 13691822274)) (node (lf 57731273498665) (lf 8560027915313891016712) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695883) (lf 9060679720) (lf 1695883) (lf 1695883)) (node (lf 1351106279510409228) (lf 131948912214056) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 128650914381908) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739664) (lf 8560027917512914272268) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14429642899) (lf 105562445217856) (lf 14429642899) (lf 14429642899)) (node (lf 12550856883) (lf 7527091336166825705524) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 1103489670241091596) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 747680008897871894) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 1053928081825529884) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244535) (lf 837769592960401462) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862863) (lf 1103500667102363686) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359035) (lf 7010510435711887654948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3441023) (lf 8560289157077627813956) (lf 581639)) (node (lf 2751782949) (lf 963869282075574312) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 1008911876358930496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16108036326) (lf 7305793433487435923464) (lf 16108036326) (lf 16108036326))) (node (node (lf 3288604689) (lf 918833289090400308) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 128649974808616) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1144037459110953056) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7969930265536739541004) (lf 1859763) (lf 1859763))) (node (node (lf 14563844233) (lf 9328951380) (lf 14563844233) (lf 14563844233)) (node (lf 3691405335) (lf 8265006135112823734324) (lf 3691405335) (lf 3691405335)) (node (lf 135804116066455) (lf 1103496267847827476) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277077) (lf 7674737329858134196246) (lf 3277077) (lf 3277077))) (node (node (lf 106113677910173) (lf 810733701544968220) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117047) (lf 8633995060882726027318) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025113761) (lf 1103503966308384816) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293511) (lf 936838889829171236) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 7969786166841337839658) (lf 548883)) (node (lf 11208532131) (lf 864776897073512476) (lf 11208532131) (lf 11208532131)) (node (lf 4362477601) (lf 1080963973644058678) (lf 4362477601) (lf 4362477601)) (node (lf 1603338648727093284) (lf 134703462858822) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 80999653353768227677749252) (lf 1053928083772227612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58826892337187) (lf 102260219002920) (lf 58826892337187) (lf 58826892337187)) (node (lf 7047159817) (lf 1144026463994544204) (lf 7047159817) (lf 7047159817)) (node (lf 15906726093) (lf 6051198665889813790732) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403094675) (lf 100064618512438) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 837764094328520748) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 1080992561483350122) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577650871) (lf 7674737328758622568468) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 123154362990688) (lf 1286173) (lf 1286173)) (node (lf 3691421737) (lf 1144013269855010868) (lf 3691421737) (lf 3691421737)) (node (lf 14967005339) (lf 1103489671180615706) (lf 14967005339) (lf 14967005339)) (node (lf 3211559) (lf 8560172040397571784730) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3162479) (lf 8560172052492199690288) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1080949679992766492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 102262635135034) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 8559919828922833928200) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385031) (lf 9060384808) (lf 385031) (lf 385031)) (node (lf 8633913991695816810634) (lf 1144019866924613672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 123153356161108) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 675616917301673996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147990677) (lf 102263910203450) (lf 12147990677) (lf 12147990677)) (node (lf 1080961229026328720) (lf 1008900880974118956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5704933397) (lf 1103496267042521096) (lf 5704933397) (lf 5704933397)) (node (lf 17114579134) (lf 720658411133599766) (lf 17114579134) (lf 17114579134))) (node (node (lf 2214846487) (lf 139647305891960) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 1080962874132430900) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364418639) (lf 1103490771363348516) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 8560172043696106668064) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 972881980499361854) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 1144000075715772444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13691822212) (lf 105559827841088) (lf 13691822212) (lf 13691822212)) (node (lf 66527500754985) (lf 7231871349203642138632) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433759) (lf 810742500255236140) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 117654455762984) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 139646433427540) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1085497268139327664) (lf 7969759128750899150860) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 100615985488019) (lf 105562176946240) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 819754094939258932) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 1103500665357533196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260685) (lf 7674638250666331865110) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148511) (lf 7527136373262611120182) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114587343) (lf 1103486373719425066) (lf 17114587343) (lf 17114587343)) (node (lf 3522875) (lf 8560036937906308562980) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 85770966990876) (lf 7969930297422576746566) (lf 1630343)) (node (lf 26940786663433) (lf 1053941275965161512) (lf 26940786663433) (lf 26940786663433)) (node (lf 4765294601) (lf 1008911877701107776) (lf 4765294601) (lf 4765294601)) (node (lf 16108036326) (lf 7674737322161552801800) (lf 16108036326) (lf 16108036326))) (node (node (lf 10805715085) (lf 963869285632622644) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 1080990361923141672) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 9371981940512506298464) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 8560289126291302236172) (lf 2023543) (lf 2023543))) (node (node (lf 118757994446996) (lf 128652189450324) (lf 118757994446996) (lf 118757994446996)) (node (lf 30239992635415) (lf 8855301945472603127860) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 1103466581167652886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 7969930271034297679894) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454623) (lf 9371756723147742019612) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911309471) (lf 100062269702198) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709957996704) (lf 1103492972131467326) (lf 123709957996704) (lf 123709957996704)) (node (lf 3195211) (lf 1044925280886259748) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 8560172049193664806954) (lf 1138821)) (node (lf 11476983971) (lf 918820091528314908) (lf 11476983971) (lf 11476983971)) (node (lf 12953567408) (lf 1035927977907241014) (lf 12953567408) (lf 12953567408)) (node (lf 61029942616103) (lf 1103500669920936016) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293082253) (lf 85769960259595) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 1053944574500093992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 112158239916108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 7010429357724455305228) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 100064618643510) (lf 12013723795) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 8265006130714777223212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360118928) (lf 1103463281693196296) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007277) (lf 8560262109091584475156) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 8053882891) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120623145) (lf 8634040095779488186420) (lf 8120623145) (lf 8120623145)) (node (lf 14899888282) (lf 1103475377931894816) (lf 14899888282) (lf 14899888282)) (node (lf 3326247) (lf 6125057710773940551712) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3342703) (lf 7674755358550294872112) (lf 872488965)) (node (lf 99517413499013) (lf 963856090218020892) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235375299) (lf 1144016568390025274) (lf 15235375299) (lf 15235375299)) (node (lf 1044962122311188646) (lf 7969669054559328321544) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81605370723245044590002182) (lf 6711214087) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 1053954470104891432) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167947789) (lf 131948912345172) (lf 5167947789) (lf 5167947789)) (node (lf 1657386792662138960) (lf 6051252709085342334988) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1237015) (lf 1144016568994218042) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 1008900881242652716) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 134699302109192) (lf 5704818709) (lf 5704818709)) (node (lf 3252619) (lf 7305649325995941199894) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 837755296490520604) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 8855473082258443518004) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357382309134366) (lf 1103503965503078436) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3375413) (lf 7969930276531855818784) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 8560181070686570725444) (lf 13221601413)) (node (lf 127005875298467) (lf 1053936877918584872) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393151171) (lf 105561170018368) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227497) (lf 7969759126551875895304) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 94567328809004) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 1144031961552699432) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 117655798054998) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 7969786150348663422988) (lf 2023669) (lf 2023669))) (node (node (lf 10805764245) (lf 112159514853452) (lf 10805764245) (lf 10805764245)) (node (lf 1387137825643986964) (lf 819754096281436212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 1103464382010146836) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211535) (lf 7231979443291280621590) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 774704905868115996) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 864791190724673590) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 1103500667370799146) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 8560081973902582349860) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9731907717) (lf 837755301926486044) (lf 8560289158177139441734) (lf 9731907717)) (node (lf 57727112241161) (lf 837769590141796392) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047159879) (lf 1144019866924908608) (lf 7047159879) (lf 7047159879)) (node (lf 1630363545429098570) (lf 7969903241739952013320) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456905) (lf 1035926879402246196) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 131949449314344) (lf 4228243495) (lf 4228243495)) (node (lf 5436465229) (lf 1080987063925211232) (lf 5436465229) (lf 5436465229)) (node (lf 8121147447) (lf 6051225691885624573972) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 9329115220) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 7896125296833490157620) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1103475377260806166) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 972859990266806294) (lf 3195163) (lf 3195163))) (node (node (lf 106113677893777) (lf 7896026204447548293148) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551833775) (lf 1144014369366638646) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 134702925987902) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 7231979452087373643814) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 7969885243834116915238) (lf 155653)) (node (lf 15101075617) (lf 819740902141902876) (lf 15101075617) (lf 15101075617)) (node (lf 9371810785588751483038) (lf 1008906378800791606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007331) (lf 1103503967650562116) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 85771235786780) (lf 972891876104011856) (lf 614411)) (node (lf 7046766629) (lf 1008906378532012072) (lf 7046766629) (lf 7046766629)) (node (lf 5436383241) (lf 1144019866925072448) (lf 5436383241) (lf 5436383241)) (node (lf 129207851638955) (lf 8560262102494514708488) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 98965107179572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 810742498980167724) (lf 12819243183) (lf 12819243183)) (node (lf 7584096337) (lf 126451891093604) (lf 7584096337) (lf 7584096337)) (node (lf 7986798647) (lf 747678909386244116) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671595675) (lf 117656804851798) (lf 10671595675) (lf 10671595675)) (node (lf 855784546461073558) (lf 963869282075836468) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901719) (lf 1103496267982045206) (lf 8120901719) (lf 8120901719)) (node (lf 3244321) (lf 6125039693076896153626) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 3424615) (lf 972870985383084074) (lf 1204359)) (node (lf 8338730055520019054755) (lf 8855355975473992138780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1080963974181027894) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1103509466550960216) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6346382602072256233604) (lf 98965375057960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 963875879145439272) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 117654455763028) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324327) (lf 7969660049559096819724) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1220629) (lf 1080963975187660854) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 918828887621337132) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 1103473177297993736) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640382) (lf 7010456384819777716246) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 720662262378037388) (lf 128650914381835) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1405158271735988264) (lf 8486511179185817124916) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 794701) (lf 1103503965234642976) (lf 794701) (lf 794701)) (node (lf 3326251) (lf 765699904965525536) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 972874283917967408) (lf 2483134469)) (node (lf 810742502000967812) (lf 1035913683048103964) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6778626117) (lf 918839882737614912) (lf 6778626117) (lf 6778626117)) (node (lf 62129454243941) (lf 8560009900915381501960) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 128652189450280) (lf 1695889) (lf 1695889)) (node (lf 11068262641749675245580) (lf 6711574568) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323589) (lf 126451891093588) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 8560009903114404757516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517546408279781031942) (lf 1008911876090232839) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 1080958476622889004) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1103473177566429196) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 7969741119849947774998) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 1008892084880736284) (lf 10805829787) (lf 10805829787)) (node (lf 102816283967642) (lf 1080962874669400116) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025162959) (lf 1103489671985922086) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227961) (lf 8560289137286418513952) (lf 3227961) (lf 3227961)))) (node (node (node (lf 73735) (lf 3359103) (lf 8191327254005001420868) (lf 73735)) (node (lf 1035927981531652230) (lf 864790088797028392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035941177349128326) (lf 8855401031261475225664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 792708308590264328) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731785) (lf 819754097288069172) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 123153356161064) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 1053965465221365856) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 8560172032700990390284) (lf 2023635) (lf 2023635))) (node (node (lf 14563860617) (lf 123154362794068) (lf 14563860617) (lf 14563860617)) (node (lf 134152566636692) (lf 7527136372163099492404) (lf 134152566636692) (lf 134152566636692)) (node (lf 118211661586583) (lf 1103478675661520916) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178773) (lf 855766399954960406) (lf 3178773) (lf 3178773))) (node (node (lf 10625756967207516225552) (lf 810733700471226396) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117051) (lf 918834385179476022) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332287299617) (lf 1103492971191943216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 8560181053094384680996) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 8560289140584953397286) (lf 286731)) (node (lf 2617548835) (lf 864776895999770652) (lf 2617548835) (lf 2617548835)) (node (lf 4362592305) (lf 9371954895824997842998) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339076) (lf 1103500669249847366) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1663115) (lf 85770967482396) (lf 1663115) (lf 1663115)) (node (lf 57727649128457) (lf 100063611633704) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047159889) (lf 1053954470104957004) (lf 7047159889) (lf 7047159889)) (node (lf 1062978719843958954) (lf 5534689831825006821388) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812127763) (lf 864791193073483830) (lf 1812127763) (lf 1812127763)) (node (lf 855780697969082534) (lf 8633895976193365557292) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 132506252353743) (lf 1053968764695822438) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783927) (lf 8560081965106489327636) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550660251) (lf 123154362826848) (lf 12550660251) (lf 12550660251)) (node (lf 1107989974220062870) (lf 1053941275965423668) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 1103469879971020826) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 8560081968405024210970) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3441003) (lf 7305793455477668479024) (lf 1335435)) (node (lf 55528894308389) (lf 85768618541084) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 864793389747929146) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 134705744560232) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 253969) (lf 105557411561483) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 1053947873035026472) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772246211) (lf 123152013983828) (lf 15772246211) (lf 15772246211)) (node (lf 110621361578709332299202606) (lf 7305586270103599759372) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12147925139) (lf 1144014369970962486) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607889) (lf 8633995055385167888428) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 1103489669972656136) (lf 1728707) (lf 1728707)) (node (lf 17114775774) (lf 7305631311597431685142) (lf 17114775774) (lf 17114775774))) (node (node (lf 87971467526284) (lf 131950724448368) (lf 87971467526284) (lf 87971467526284)) (node (lf 1531963) (lf 9371954894725486215220) (lf 1531963) (lf 1531963)) (node (lf 630813) (lf 1103478676735262756) (lf 630813) (lf 630813)) (node (lf 3457325) (lf 792721502729797664) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3473779) (lf 7969876249829001691198) (lf 4630814725)) (node (lf 56628540153895) (lf 8855491083462813499420) (lf 56628540153895) (lf 56628540153895)) (node (lf 112163408068740) (lf 918839885153534016) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642343) (lf 738665113061720072) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302663) (lf 8053391371) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 8053751848) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 1144042956669141076) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506990739632) (lf 6272640659568023879692) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12282224791) (lf 1035933476472012864) (lf 12282224791) (lf 12282224791)) (node (lf 12282388643) (lf 819754093865517108) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1103490769752735756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 6494019608349008805910) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 85769960357916) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956091) (lf 8633913996089433210934) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967038159) (lf 1103509463195516966) (lf 14967038159) (lf 14967038159)) (node (lf 3391803) (lf 7231871364596804927524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3473791) (lf 999906876798517316) (lf 1122439)) (node (lf 22542605918217) (lf 1008905279020367912) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436399685) (lf 8486511185782886891584) (lf 5436399685) (lf 5436399685)) (node (lf 16108036326) (lf 7674728314962298044424) (lf 16108036326) (lf 16108036326))) (node (node (lf 5436088337) (lf 98965106884660) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 131948912345128) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8634112177562782056544) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 8560226075896518934540) (lf 1728691) (lf 1728691))) (node (node (lf 14563942537) (lf 126452897726548) (lf 14563942537) (lf 14563942537)) (node (lf 4228309031) (lf 864790091213045812) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571270) (lf 1103500665894404116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 7969885235038023893014) (lf 3162391) (lf 3162391))) (node (node (lf 123705863954589) (lf 8633886960198017777692) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117039) (lf 918834387595395126) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709622460577) (lf 1103509463866605616) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342663) (lf 8191327236412815376420) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 8560081977201117233194) (lf 548899)) (node (lf 11476967587) (lf 8633941003393546321948) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 100063612010550) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 1103496271471706186) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 1053928084040663068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 963872580610506792) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101532535098593296452) (lf 1008918473428697164) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906726061) (lf 6124985642184786214924) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 100064886947894) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 8264979109117012951084) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 1144042956669255786) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147481) (lf 7969885233938512265236) (lf 8121147481) (lf 8121147481))) (node (node (lf 18143888236565) (lf 123154631426144) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623157) (lf 8265105214304626065460) (lf 8120623157) (lf 8120623157)) (node (lf 14966939803) (lf 1103500666297057306) (lf 14966939803) (lf 14966939803)) (node (lf 3227943) (lf 7969930273233320935450) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3260783) (lf 7969885249331675054128) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 85769960718364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1008908577824047162) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 8559955857719852957704) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 9328820264) (lf 385055) (lf 385055)) (node (lf 8633913990596238000266) (lf 112155823800360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 1144037459110920276) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 6051225687487578062860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12147925125) (lf 1008908580441292858) (lf 12147925125) (lf 12147925125)) (node (lf 8855301943827497320592) (lf 94564711563308) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973385285) (lf 1103500665089097736) (lf 5973385285) (lf 5973385285)) (node (lf 140204243140798) (lf 6125057705276382412822) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228128799) (lf 774704900767809564) (lf 4228128799) (lf 4228128799)) (node (lf 1414162721943142426) (lf 98964100382772) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393488019486) (lf 1103492970386636836) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244337) (lf 882793495277371424) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 1044939574537420862) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 94563637493800) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 1035933474257272896) (lf 1630279) (lf 1630279)) (node (lf 7047274537) (lf 7969741112153366380552) (lf 7047274537) (lf 7047274537))) (node (node (lf 1695903) (lf 819749699241558060) (lf 1695903) (lf 1695903)) (node (lf 130303739125925) (lf 1035945568885194792) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027648652) (lf 1008923970986836054) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974947) (lf 8560054939110678544396) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 105561169854475) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 8486322028001467220020) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 1103503963892465676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293453) (lf 7969786155846221561878) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 7527046286976412385308) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705591) (lf 864791189650931766) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587295) (lf 1103489672254357546) (lf 17114587295) (lf 17114587295)) (node (lf 3162431) (lf 7969759141945038684196) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1122313) (lf 774704907143184412) (lf 8560226107782356140102) (lf 1122313)) (node (lf 57727649128487) (lf 1080962874132037672) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973352519) (lf 9371954901322555981888) (lf 5973352519) (lf 5973352519)) (node (lf 1966313) (lf 7969885227341442498568) (lf 1966313) (lf 1966313))) (node (node (lf 11879456909) (lf 1008905281637974068) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 126451891093544) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 8855491120846208843872) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 7305586274501646270484) (lf 8523817079) (lf 8523817079))) (node (node (lf 118757323341960) (lf 131950724382804) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638307581975) (lf 864790092555223092) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1103469879702585366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293463) (lf 8560226081394077073430) (lf 3293463) (lf 3293463))) (node (node (lf 10805813393) (lf 7084369465202851627036) (lf 10805813393) (lf 10805813393)) (node (lf 140200551866551) (lf 1053942375477051446) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976446263456) (lf 1103496270666399806) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244363) (lf 7231916401692590342182) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 8560181056392919564330) (lf 1204357)) (node (lf 12013854883) (lf 8265060165114212745244) (lf 12013854883) (lf 12013854883)) (node (lf 12953567392) (lf 9371981917422762115126) (lf 12953567392) (lf 12953567392)) (node (lf 57731273252903) (lf 1103503968455868496) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479126669) (lf 85771236081692) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 1080966172666970152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094859710474) (lf 1035940072535146572) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1080994218401956012) (lf 7231790286609372577804) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14161207443) (lf 100062269456395) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 8633941012189639344172) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855446076609906966672) (lf 1103464381204840456) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1999084) (lf 972858890755178516) (lf 1999084) (lf 1999084))) (node (node (lf 88521223397525) (lf 9329115236) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362510377) (lf 8855401024664405458996) (lf 4362510377) (lf 4362510377)) (node (lf 14899822746) (lf 1103489671583268896) (lf 14899822746) (lf 14899822746)) (node (lf 3162411) (lf 8560027928508030550048) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 7969930285327948841008) (lf 1409359877)) (node (lf 810742502000967812) (lf 1008892085149630492) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8338874188302428700867) (lf 1035930176930496570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 8191029983444245594120) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187979) (lf 9060515880) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 1080976068271767592) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 8053882964) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138928) (lf 6125039685380314759180) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10256632915856606773254) (lf 105562176651328) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691421747) (lf 1008900882584829996) (lf 3691421747) (lf 3691421747)) (node (lf 12544182333624451366932) (lf 1103463281961631756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 864776894657396764) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 1035926878395613236) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321431) (lf 1103509463061299236) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 8560226086891635212320) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 8560199085085080240196) (lf 11074183301)) (node (lf 127005875364007) (lf 94566053412904) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 1144019866924777536) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121032805) (lf 8560054936911655288840) (lf 8121032805) (lf 8121032805))) (node (node (lf 1140957193) (lf 94567328940076) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 123152013983784) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 9371981935014948159574) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 8560081960708442816524) (lf 2007267) (lf 2007267))) (node (node (lf 10134659209) (lf 112158239719435) (lf 10134659209) (lf 10134659209)) (node (lf 99517816152213) (lf 9371765743541136310324) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1103466581033435156) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244303) (lf 7305766419586253045782) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777233) (lf 6715425576528734748700) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251522628260181950494) (lf 8633941017687197483062) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018385) (lf 1103509463463952426) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 792723701753053220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79174032212100) (lf 864776899422322716) (lf 1044943972583931974) (lf 79174032212100)) (node (lf 3288670245) (lf 864791188308672552) (lf 3288670245) (lf 3288670245)) (node (lf 5973270537) (lf 1035933475465379904) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545429098538) (lf 8560199052099731406856) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940553) (lf 1053941277911760948) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 1144046255204073512) (lf 7449468967) (lf 7449468967)) (node (lf 6510223439) (lf 9372026976508780085344) (lf 6510223439) (lf 6510223439)) (node (lf 8523800679) (lf 6051252713483388846100) (lf 8523800679) (lf 8523800679))) (node (node (lf 85231410240267290920763402) (lf 139647037456468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 8265060178308352278580) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 1103478675795738646) (lf 5973401685) (lf 5973401685)) (node (lf 3244315) (lf 8560289131788860375062) (lf 3244315) (lf 3244315))) (node (node (lf 123705863938193) (lf 8264961085922410414108) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551833759) (lf 963870382527004726) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 7305766428382346068006) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 8191246172719034187814) (lf 286725)) (node (lf 123708011454609) (lf 9371765730346996776988) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588483047582) (lf 8634085132875273601078) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15772442819) (lf 1103509465208782916) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 963856091224653852) (lf 8560289168072744091736) (lf 1155211)) (node (lf 57727112224777) (lf 100062269456424) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047159877) (lf 1008918473160163404) (lf 7047159877) (lf 7047159877)) (node (lf 129758144512202) (lf 972852293685411848) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 1204243) (lf 98964099989515) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 9371756731943835041836) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 128650914381924) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986667575) (lf 6494019607249497178132) (lf 7986667575) (lf 7986667575))) (node (node (lf 102814874558611) (lf 117657073287254) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220161190) (lf 1008905279020630068) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 1103500666028621846) (lf 6510288981) (lf 6510288981)) (node (lf 3277089) (lf 7969714100451206758426) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3457383) (lf 7674701315354766327856) (lf 1335431)) (node (lf 1351717) (lf 918820093944234012) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 1144014369366933558) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 134704670818392) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7526974222789667537028) (lf 100064618266664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204227498147) (lf 1008911876090232872) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772262603) (lf 1053959967663112276) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324303) (lf 8191020978444014092300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801187861) (lf 100064618807350) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 7896125292435443646508) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761491) (lf 1103475376321282056) (lf 1761491) (lf 1761491)) (node (lf 1720444884563509310) (lf 8191048005539336503318) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 87971467575444) (lf 128652189565034) (lf 87971467575444) (lf 87971467575444)) (node (lf 11511308769138041061416) (lf 8634085131775761973300) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 794653) (lf 1103509462792863776) (lf 794653) (lf 794653)) (node (lf 3375405) (lf 7010555469509138186272) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 8560289146082511536176) (lf 4630618117)) (node (lf 98967590576260) (lf 1053928081826021404) (lf 98967590576260) (lf 98967590576260)) (node (lf 6778691653) (lf 8265060184905422045248) (lf 6778691653) (lf 6778691653)) (node (lf 66527500755045) (lf 6125057697579801018376) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 131948911853575) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458380) (lf 126450682986536) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 1144040757645852756) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 6272631652368769122316) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671546515) (lf 1008911876090232843) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 6863008549512073887796) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470535) (lf 1103478675124649996) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 8191102048734865047574) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 85768618180636) (lf 10805829783) (lf 10805829783)) (node (lf 855786745484361882) (lf 9372026952319524274228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862871) (lf 1103492970520854566) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277113) (lf 1044923081863004192) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3383707) (lf 8560262135479863541828) (lf 188423)) (node (lf 8486322024707295297670) (lf 918833285130780712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 963875881427320896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161833) (lf 7969849198544423469064) (lf 7584161833) (lf 7584161833))) (node (node (lf 3288473609) (lf 864790093561856052) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 1144037459110920232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 1080987063388242016) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7674737324360576057356) (lf 2023603) (lf 2023603))) (node (node (lf 10805747849) (lf 123154631229524) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 864790090139303988) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1103489670777962516) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 7969876227838769135638) (lf 3195157) (lf 3195157))) (node (node (lf 10625756967207516209168) (lf 7896017197248293535772) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691372719) (lf 8265060179407863906358) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179345) (lf 1103496269726875696) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 8560199067492894195748) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3244383) (lf 7010555475006696325162) (lf 548875)) (node (lf 2885984291) (lf 7896071240443822080028) (lf 2885984291) (lf 2885984291)) (node (lf 4362592289) (lf 1035927976699265078) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727339044) (lf 1103503967784779846) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1155085) (lf 85771235917852) (lf 1155085) (lf 1155085)) (node (lf 7046766601) (lf 1144014369366392872) (lf 7046766601) (lf 7046766601)) (node (lf 5973352457) (lf 1080976068271833164) (lf 5973352457) (lf 5973352457)) (node (lf 129207784521898) (lf 5682263784414951669772) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5570256915) (lf 864791188308672523) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 819749698234925100) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1080990362460094566) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781975) (lf 792714905660030996) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 123154631262304) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 1080962874132299828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 1103475377529241626) (lf 15101272279) (lf 15101272279)) (node (lf 3260709) (lf 8191210137324945391642) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3457387) (lf 7674728336952530599984) (lf 1597579)) (node (lf 55528894341157) (lf 1035913683047972892) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 864793391090106426) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 5460866824533992112136) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647185) (lf 105562444922920) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 1080969471201902632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 1035951066443415636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110621361574202983892762670) (lf 7969669056758351577100) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 99516339626131) (lf 864793392096739386) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544912) (lf 918828890037256236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 1103490769484300296) (lf 1728659) (lf 1728659)) (node (lf 17114775742) (lf 7969714098252183502870) (lf 17114775742) (lf 17114775742))) (node (node (lf 1302559) (lf 139647037456504) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1035926877187637300) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1103486373316771876) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 7969849211738563002400) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 7969885257028256448574) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1053928082765594652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13222035588) (lf 963875879145603136) (lf 13222035588) (lf 13222035588)) (node (lf 62129454243881) (lf 6494001586253917896712) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1433735) (lf 9329115176) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 139646433132584) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 131949449314388) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506990543024) (lf 8560036924712169029644) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14429708439) (lf 1053947874981527616) (lf 14429708439) (lf 14429708439)) (node (lf 12282388627) (lf 7896026217641687826484) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1103492968776024076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 765694407407386646) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956087) (lf 837769594302578742) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587351) (lf 134701315375142) (lf 17114587351) (lf 17114587351)) (node (lf 3440955) (lf 7305658340891777351716) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3506559) (lf 1044942873072304196) (lf 1237127)) (node (lf 57727112241189) (lf 98962757812264) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973270597) (lf 8634085138372831739968) (lf 5973270597) (lf 5973270597)) (node (lf 16108036326) (lf 7969876220142187741192) (lf 16108036326) (lf 16108036326))) (node (node (lf 5436219409) (lf 98965375320116) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 8053882920) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 8855473106447699329120) (lf 14027448519) (lf 14027448519)) (node (lf 1108019663920054450) (lf 936825695689637900) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 87970997764232) (lf 126453166162004) (lf 87970997764232) (lf 87970997764232)) (node (lf 4228309015) (lf 8486367063997741006900) (lf 4228309015) (lf 4228309015)) (node (lf 8191327264458147414166) (lf 1103509461987557396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 8191246163922941165590) (lf 3211543) (lf 3211543))) (node (node (lf 12953329823) (lf 8855247889082935050268) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117023) (lf 963870381587464246) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709958062288) (lf 134701986463792) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457353) (lf 8560262117887677497380) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 855777395071238186) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 864776898415689756) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 1144014369366769718) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273482311) (lf 1103500669518282826) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 81000834017446539126980612) (lf 1080949681804935196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 1008908577555300392) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 1008918474770874444) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 6272559594774731063308) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 963870384875814966) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 837764096744439852) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670284) (lf 1144046255204139120) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121032793) (lf 8560226080294565445652) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143888236557) (lf 131950724382820) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362526761) (lf 963869283015376948) (lf 4362526761) (lf 4362526761)) (node (lf 14161633435) (lf 1103509462390210586) (lf 14161633435) (lf 14161633435)) (node (lf 3260711) (lf 8560226083593100328986) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 8560181059691454447664) (lf 7158066364012550996100)) (node (lf 88255274414894044227608580) (lf 1144000075715477532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15235342531) (lf 1008908579166224442) (lf 15235342531) (lf 15235342531)) (node (lf 1108013067185963206) (lf 6272568599774962565128) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 647199) (lf 117656804573224) (lf 647199) (lf 647199)) (node (lf 8633913991695749628042) (lf 1008918473160097832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 126450683117652) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 6125012663782550487052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626117) (lf 102263642062906) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080969475564880016) (lf 94566053740588) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5973385237) (lf 1103503963624030216) (lf 5973385237) (lf 5973385237)) (node (lf 3187075) (lf 7010501420816051503126) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 810733698323644444) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276715) (lf 1144013269855141940) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357932668928030) (lf 1103496268921569316) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260721) (lf 7674737335355692335136) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 7674737355146901635140) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1008900880973791272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912925767) (lf 1053947873035190336) (lf 6912925767) (lf 6912925767)) (node (lf 66528037642341) (lf 8191102041038283653128) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695919) (lf 819749699509993516) (lf 1695919) (lf 1695919)) (node (lf 130303739125901) (lf 1080981565829988392) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1008923972329013334) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 765688909849247756) (lf 811059) (lf 811059))) (node (node (lf 118209782210711) (lf 105562445381696) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187621) (lf 8633895980591412068404) (lf 3557187621) (lf 3557187621)) (node (lf 122610110882003) (lf 1103509461450686476) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326221) (lf 8560081966206000955414) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 774704903452196892) (lf 14966841503) (lf 14966841503)) (node (lf 96111964126363120197550110) (lf 7896071254737473241142) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699579599) (lf 1103490771766001706) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244351) (lf 8560054952304818077732) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2751602697) (lf 819740903148535836) (lf 8560262136579375169606) (lf 2751602697)) (node (lf 2751782921) (lf 98964099989544) (lf 2751782921) (lf 2751782921)) (node (lf 7047094343) (lf 1080969471202197568) (lf 7047094343) (lf 7047094343)) (node (lf 1925227) (lf 8191246156226359771144) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 1008905281906409524) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 128650914381864) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1053965466160939104) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 8559964871516177481748) (lf 8121147495) (lf 8121147495))) (node (node (lf 118757994446984) (lf 9060679764) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015642841255) (lf 9371810779537410097204) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 1103472078725873686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 936831193247776790) (lf 3326231) (lf 3326231))) (node (node (lf 12953329821) (lf 7527091322972686172188) (lf 12953329821) (lf 12953329821)) (node (lf 140200551866543) (lf 1080963973643927606) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709555343520) (lf 1103500668712976446) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260747) (lf 7969786164642314584102) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 891806192090267690) (lf 1335429)) (node (lf 15235080355) (lf 918820092602056732) (lf 15235080355) (lf 15235080355)) (node (lf 106115624206496) (lf 8855491097756464660534) (lf 106115624206496) (lf 106115624206496)) (node (lf 56631493189671) (lf 1103509466014089296) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552868493) (lf 1144000076588236828) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218878664867) (lf 102262634922024) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175328513094792527882) (lf 1080976068808933452) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856929895) (lf 7305577262904345001996) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 1035927978913873974) (lf 12013756563) (lf 12013756563)) (node (lf 91882494649641645491159056) (lf 8855301941074556616748) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898670224) (lf 1103466580228128776) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2089087) (lf 8560289130689348747284) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397517) (lf 126452897874022) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705077) (lf 963869284357554228) (lf 8120705077) (lf 8120705077)) (node (lf 14094516378) (lf 1103490771094913056) (lf 14094516378) (lf 14094516378)) (node (lf 3195179) (lf 6272640670563140157472) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 8560226095687728234544) (lf 2483101701)) (node (lf 98967590576290) (lf 8486511165991677591580) (lf 98967590576290) (lf 98967590576290)) (node (lf 1613893) (lf 1053944575440011322) (lf 1613893) (lf 1613893)) (node (lf 1108013067185733798) (lf 8559964864919107715080) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1187975) (lf 6711214091) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 112158239719464) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 139646433263700) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312605488242360368) (lf 7305631306099873546252) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10256777031044682629126) (lf 105562445086784) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 9371954890327439704108) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1103466580496564236) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 8560027923010472411158) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 918820090991149084) (lf 4228112407) (lf 4228112407)) (node (lf 104466155454634) (lf 8855491096656953032756) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321423) (lf 134701181157412) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 936836690805915680) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 7969930296323065118788) (lf 13221666949)) (node (lf 819750800901554310) (lf 1144008871808172072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044291) (lf 8265105220901695832128) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 7231916385199915925512) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 1053936880133685292) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 1035951066443415592) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1053959968602800214) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 792710507613519884) (lf 2007251) (lf 2007251))) (node (node (lf 14563860629) (lf 112159515148364) (lf 14563860629) (lf 14563860629)) (node (lf 134152566751396) (lf 837768492375031860) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415303) (lf 1103469879568367636) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260687) (lf 7969849206241004863510) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808796176) (lf 6862999529118679597084) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405495) (lf 8855301946572114755638) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018337) (lf 134701583810602) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 7969849213937586257956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106507) (lf 864776899690758172) (lf 8560262138778398425162) (lf 106507)) (node (lf 26940786647049) (lf 918834384642424872) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047012361) (lf 1053947873974894656) (lf 7047012361) (lf 7047012361)) (node (lf 1630363545428901930) (lf 7969930263337716285448) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879587985) (lf 1053941278180196404) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 139646433427496) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 1144037459111116896) (lf 6510223437) (lf 6510223437)) (node (lf 8523800663) (lf 8560009907512451268628) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404098780955983101962) (lf 139647305891924) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322663) (lf 8633995059783214399540) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 1103486372377247766) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 999881588031078422) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454621) (lf 819740900799725596) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084410014100092207262) (lf 8486466144289054965814) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 1103492972534120516) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 7969849215037097885734) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 8560226090190170095654) (lf 548869)) (node (lf 8265006124671624773776) (lf 837755300651417628) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371806279240076607646) (lf 8855446061760190873654) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772442787) (lf 134703328641092) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 1008892087498440732) (lf 1044953868188581976) (lf 1269899)) (node (lf 3288670217) (lf 1053942375476805672) (lf 3288670217) (lf 3288670217)) (node (lf 5973254153) (lf 112156897607756) (lf 5973254153) (lf 5973254153)) (node (lf 129758144512170) (lf 8560289124092278980616) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 1543675923) (lf 98965375615028) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 819749695819005996) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 131949449314404) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783975) (lf 765693307895758868) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537361555) (lf 1144031962157006934) (lf 10537361555) (lf 10537361555)) (node (lf 1107989974220161174) (lf 98962758074420) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769429) (lf 1103509462121775126) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293473) (lf 6125057707475405668378) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597575) (lf 3359083) (lf 7969849220534656024624) (lf 1597575)) (node (lf 29140078370853) (lf 9371864809538799108124) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033746499) (lf 864793388674187322) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 1103509466953613406) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046280383705464964) (lf 100059182333963) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167038635) (lf 105559827677224) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198019) (lf 1080981565829988436) (lf 13893198019) (lf 13893198019)) (node (lf 110620845065368920025317422) (lf 8559955859918876213260) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182836931262867980292) (lf 100063611633675) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132504104607917) (lf 8265060173910305767468) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 1103478674856214536) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884026638398) (lf 8559982887014198624278) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 87971467575436) (lf 131950456012912) (lf 87971467575436) (lf 87971467575436)) (node (lf 1405189058732671028) (lf 8855446060660679245876) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 696397) (lf 1103473179177041956) (lf 696397) (lf 696397)) (node (lf 3391789) (lf 7969786161343779700768) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 999895881682239536) (lf 2483200005)) (node (lf 1368103) (lf 85769960849436) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 918839883811356736) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274597) (lf 6493992579054663139336) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433739) (lf 131948911853579) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 128649974677544) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 1080992560946430036) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 7969732107153134878732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 1008911878976176192) (lf 12282159251) (lf 12282159251)) (node (lf 12148170899) (lf 7084369478396991160372) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470487) (lf 1103486371706159116) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260681) (lf 8560036930209727168534) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 1035913683047612444) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 1144013269855305780) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 1103496269055787046) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309881) (lf 6494001601647080685604) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3408255) (lf 972885279034245188) (lf 319495)) (node (lf 26940786663461) (lf 98961684070440) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575865442438) (lf 9371909865326282195008) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121032745) (lf 8560145008904202862600) (lf 8121032745) (lf 8121032745))) (node (node (lf 5435957257) (lf 864790093830291508) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 126450683117608) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 123153356193888) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7969885229540465754124) (lf 1859795) (lf 1859795))) (node (node (lf 14563942549) (lf 9060515924) (lf 14563942549) (lf 14563942549)) (node (lf 4228309043) (lf 7896071253637961613364) (lf 4228309043) (lf 4228309043)) (node (lf 122609976533143) (lf 1103490770289606676) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 8560172038198548529174) (lf 3227925) (lf 3227925))) (node (node (lf 10805829789) (lf 8264952078723155656732) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372703) (lf 918834386253217846) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179297) (lf 1103500667773452336) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260743) (lf 8560226089090658467876) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 7305703380186586021930) (lf 286739)) (node (lf 2886000675) (lf 8265006121918684200988) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 1053942375477182518) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 1103509465343000646) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 42334217805837) (lf 1035913685262712860) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 864793387331960872) (lf 1400875) (lf 1400875)) (node (lf 7047094281) (lf 112158239785036) (lf 7047094281) (lf 7047094281)) (node (lf 16175177963) (lf 5903624713299868942348) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 918834388602028086) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 9371765739143089799212) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 1144040757646000230) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 8560145015501272629268) (lf 16577781943) (lf 16577781943))) (node (node (lf 6862900449933387776138) (lf 1035951068926492768) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362526773) (lf 98964100251700) (lf 4362526773) (lf 4362526773)) (node (lf 15034163414) (lf 1103486372645683226) (lf 15034163414) (lf 15034163414)) (node (lf 3162407) (lf 7969876230037792391194) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3539307) (lf 7969876242132420296752) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1053928081825890332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235326147) (lf 102261292957754) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 7969624018563054534664) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253963) (lf 112159514787880) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 105561169854504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 1053965465221333076) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8559964867118130970636) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 102263641767994) (lf 10537312389) (lf 10537312389)) (node (lf 1080969475564880044) (lf 9371864818334892130348) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5704933445) (lf 1103492968507588616) (lf 5704933445) (lf 5704933445)) (node (lf 140204243140798) (lf 8560009908611962896406) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846491) (lf 139646433427467) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 1053941275965554740) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701911) (lf 1103489671851704356) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 7969876233336327274528) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 8560262132181328658494) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1080949680529866780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112163408068740) (lf 1008911876090396736) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121032807) (lf 7010510420318724866056) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695879) (lf 139646432772107) (lf 1695879) (lf 1695879)) (node (lf 130304007577771) (lf 1008923970718318632) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697804) (lf 1144046255204073556) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132506722107568) (lf 6494019602851450667020) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14429905047) (lf 1053947875249963072) (lf 14429905047) (lf 14429905047)) (node (lf 12550824099) (lf 8264961099116549947444) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1103496267310956556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 7305703369191469744150) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956063) (lf 9371783759039157452854) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967038111) (lf 1103478677137915946) (lf 14967038111) (lf 14967038111)) (node (lf 3473723) (lf 7674593222366639472676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3539327) (lf 8560199086184591867974) (lf 1368199)) (node (lf 3288670247) (lf 1035926877187244072) (lf 3288670247) (lf 3288670247)) (node (lf 7047012421) (lf 8855446067257749012544) (lf 7047012421) (lf 7047012421)) (node (lf 1908966) (lf 8560172030501967134728) (lf 1908966) (lf 1908966))) (node (node (lf 9731940489) (lf 963869285364187188) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 139646433263656) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1035951067651424352) (lf 14966989007) (lf 14966989007)) (node (lf 2007221) (lf 8560262104693537964044) (lf 2007221) (lf 2007221))) (node (node (lf 972865490509791368) (lf 128651921014868) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3691307031) (lf 8633941016587685855284) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571222) (lf 134700107415572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 891795196973989910) (lf 3227927) (lf 3227927))) (node (node (lf 15100813471) (lf 810733702887145500) (lf 15100813471) (lf 15100813471)) (node (lf 105015911309487) (lf 1008906378532257846) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709958062240) (lf 1103489673596534846) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162443) (lf 972867686848200740) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 7969876238833885413418) (lf 1106053)) (node (lf 15235063971) (lf 9371810766343270563868) (lf 15235063971) (lf 15235063971)) (node (lf 106115624206496) (lf 8634112154473037873206) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616135) (lf 1103509465611436106) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017453136196747268) (lf 85770967646236) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 102261292744744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 1035940071327170636) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177901) (lf 6493920523659648335884) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 864785692092792876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322190992) (lf 1103458883646619656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264484952) (lf 936830093736149012) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15944730714125) (lf 9060679780) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120705079) (lf 8486466143189543338036) (lf 8120705079) (lf 8120705079)) (node (lf 14899888330) (lf 1103472079396962336) (lf 14899888330) (lf 14899888330)) (node (lf 3309863) (lf 8560262112390119358490) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3309935) (lf 891809490625151024) (lf 1089541)) (node (lf 99517413499043) (lf 8265105201110486532124) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 102262635266106) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185963174) (lf 7010438362724686807048) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 647215) (lf 123154362794024) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 112156897542184) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 128649974808660) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 7969687071156861091852) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810733704834072708) (lf 102262634921995) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1080969475564863632) (lf 1144008871808499756) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 1103509461182251016) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7231862349700968775702) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 819740897712603164) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 8634112153373526245428) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424395685918) (lf 1103500666968145956) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309873) (lf 7969885240535582031904) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 7969885260326791331908) (lf 11074117765)) (node (lf 127005338427555) (lf 94564711235624) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 1080969471202066496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161893) (lf 8560036922513145774088) (lf 7584161893) (lf 7584161893))) (node (node (lf 7600842271574581133446) (lf 94567060373548) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 117655797940264) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1035945568885309526) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 7010555458514021908492) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 1144019867529101376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557072917) (lf 8855256909476329340980) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748167) (lf 134699570544652) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162383) (lf 792716005171658774) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 774704904525938716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608856891438) (lf 8265006136212335362102) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 9371954918370892693662) (lf 1103496269324222506) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3277119) (lf 7969786163542802956324) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740061023700435124228) (lf 819740903416971292) (lf 972886378545872966) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 1144013269854748712) (lf 7046766631) (lf 7046766631)) (node (lf 5436399625) (lf 105561170149440) (lf 5436399625) (lf 5436399625)) (node (lf 61030076604459) (lf 8560181037701221892104) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 98965107015732) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 1144042956669141032) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 9371999954911015813216) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 675621315348185108) (lf 8121147479) (lf 8121147479))) (node (node (lf 118757994430600) (lf 8053751819) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015642841239) (lf 918833285667848244) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1103473178237517846) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 8560262110191096102934) (lf 3162395) (lf 3162395))) (node (node (lf 15100813469) (lf 819740899725983772) (lf 15100813469) (lf 15100813469)) (node (lf 140200551866527) (lf 100063611879478) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 1103509464806129726) (lf 1859683) (lf 1859683)) (node (lf 3293515) (lf 8560081975002093977638) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 8560226092389193351210) (lf 1597573)) (node (lf 12013887651) (lf 8486421093999130017820) (lf 12013887651) (lf 12013887651)) (node (lf 12953452704) (lf 1053942376416755766) (lf 12953452704) (lf 12953452704)) (node (lf 61029808136231) (lf 134704133947472) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479093893) (lf 94567328481320) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 918839882200645672) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893214411) (lf 1144026463994839116) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574827) (lf 7453151215494289850380) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161240211) (lf 1053942377423388726) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 864785694508711980) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653840) (lf 1103469878763061256) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826438225983) (lf 1044916484793237524) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 1144040758250029158) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120606761) (lf 9371909858729212428340) (lf 8120606761) (lf 8120606761)) (node (lf 122059885199514) (lf 1103496268653133856) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244331) (lf 8560036935707285307424) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 936845486898937904) (lf 4630585349)) (node (lf 94569074278532) (lf 8634085118581622439964) (lf 94569074278532) (lf 94569074278532)) (node (lf 5704818755) (lf 1080966173204283450) (lf 5704818755) (lf 5704818755)) (node (lf 1108012517094375590) (lf 6272586614173472079880) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302673) (lf 9328951336) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 117653516222504) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1053968763756265556) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792259289136) (lf 7674566187574735667212) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10256777044238822162438) (lf 963875882433953856) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959873587) (lf 94566053871660) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1103469879031496716) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 7010510428015306260502) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 85767544438812) (lf 6375596055) (lf 6375596055)) (node (lf 104466155454618) (lf 1053941276905127988) (lf 104466155454618) (lf 104466155454618)) (node (lf 17114603743) (lf 1103478676869480486) (lf 17114603743) (lf 17114603743)) (node (lf 3473717) (lf 8560262115688654241824) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 8560226106682844512324) (lf 13221798021)) (node (lf 1035923583015338118) (lf 819754091852234792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 963875880085143616) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258153) (lf 7969786148149640167432) (lf 7047258153) (lf 7047258153))) (node (node (lf 3288473613) (lf 94566053412875) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 1053965465221333032) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 1144031961552978006) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 7231979437793722482700) (lf 2007219) (lf 2007219))) (node (node (lf 10805764233) (lf 117656804573268) (lf 10805764233) (lf 10805764233)) (node (lf 134152566751380) (lf 8264979113515059462196) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441649815) (lf 1103472078591655956) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293455) (lf 8191210135125922136086) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652048) (lf 7084360458003596869660) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405487) (lf 864791192066850870) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 1103489672657010736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 8560145024297365651492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 918820095219302428) (lf 8191327260602071187536) (lf 221195)) (node (lf 57727649128485) (lf 100061195714600) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973352517) (lf 9371999937318829768768) (lf 5973352517) (lf 5973352517)) (node (lf 1630361895557480490) (lf 8560226073697495678984) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14027071633) (lf 1080962875676033076) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 810742496564248620) (lf 11879702699) (lf 11879702699)) (node (lf 7583965261) (lf 1053968763756265572) (lf 7583965261) (lf 7583965261)) (node (lf 8523800631) (lf 8560027921910960783380) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404224882845061103626) (lf 1008923973335646294) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135802505322647) (lf 918833288083767348) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288983) (lf 1103489670912180246) (lf 6510288983) (lf 6510288983)) (node (lf 3178785) (lf 1044917584304865302) (lf 3178785) (lf 3178785))) (node (node (lf 12953329809) (lf 8633895967397272535068) (lf 12953329809) (lf 12953329809)) (node (lf 9371810785588751548590) (lf 8634040096878999814198) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15772475619) (lf 1103496271069052996) (lf 15772475619) (lf 15772475619)) (node (lf 3391829) (lf 8560145025396877279270) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p35784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4e3c9884d0fa91fe63ed87f8a2931d2c3bbc85d0eed44fe890829322911d5e0748083230a178c89f87568277041c09d5205810e073c8ba52038062006c226514f820e453a85bc051216d48060e280d6a3ff084411f51fd8d8e03e4180841b066947b627a863e8ebb019c8f640b98eba02e28c2c4d7230947ee08091f989da035a8bac101226313bc06b476fa2ea02523b4c8350ed11d6e03180b900c61d6c426876f226147de06b80f301fa06aa8d5c06f235542d685a81e2a3eb109c8e95155a2aa02e28f9c2f3224147c608091ee8fc71f8c3f8c85f0fe147be04482ff01ad47b61b58254a3d70ca406b45b98e3e16e28abc0b922ae04f28f4c37b080d479e2c685f4a3cb03cc8f1c06f0602035a8f0c203083947760dc807f23b9477e1b98796a3bb042c1b99188a3b700e404a47618ec202e28ecc71f07b5475e031813ca3ab052c1c351d38cee12728e8c7570171448e891824e908f218442386d6a39f03943cb51cd84260b9a53cc3cb14f1472e031826b007a01da8e4c3ad07a9471e3a287b2a38b103c18e5135835a02fc068871f0d560f64357840906691e5e031916b10221e5c126800f000a44d28b5c0630e921dcc8b55155a2aa094a8e1c71f07b11f5e41a87d6a3831b1c1985137817244dc0f151bf856e0cb23d0c8110f4146f610982e28fd71f6c3f55175a2ea02e23acc7590171462e8c581dca377084411d51b9817e0cb28dbc7450e9d46d6085813a852f0eb414b511380de444a8d9c081052d46c643387cb90c21f2a8d7c06301c606c40ee813b216b456c3c147fb80d6013c85a47558ff61f6c3aa51ad81e60b5c19651ab8c5e119a8bdc08501e60b5c8bd51a9840617d239ec73d0ff5469e180825ca34b15d40b0856aa3470f1c20d51a182b2106a889c3012225214e42a88528ebf1d7c05c486d9012205443647ff90c21ffa868c33d07611e6e3cd90d1062d467e0fe841ca33b1434366519b8dfa16bc3925199839a101a8cbc1f50355465619f83d307614466078911890c7219443190fca327294c2d489b2a32321743cd518f841e187c12a518d909a1e4a8c5c7830e8b21343a2518980ca02e48ab8142a30f1ebc18e518581da02e23e4c8650f91460e0698406a3031e748b283188e9b217c3a6517fa23a0c628bed097102d44be36b912f102d45ee02b80a2a2f3217c3ce5155a2aa1e4a8bbc1fd083d45b6033916ca2eb1d5c42e874aa2e7057c20f517181be0afc18c473d81721cf43b0516f8eb602e23f2c84d0fc945b6107824ea2a7109c2a584568e7301948a9473580ca039414380b90eae1d6c39a87390e821dbc8b5c077000604ea8b4c051216545468a880b8a2cf1d348b2c85f0f61458e0859152a2c3022c8afc4eb01ad45768ab80b8a2a7454c05c515b909a1dba8acc0e90822447a8abc76f22ab21343ad51538eba432c09d51518ebe1ede18d873b8e761eda88cc085034244628a7c06506ae0e8c09d87c10ed721743b5514d80ca00f4071911b80ee02e488d87408efb20d43be514b83ea107a8a4d0d3062d44c612e836502751e3e898878ea28f06dc09d514588220c5a8a1c85d0f1d1de642f87788fc321743f05141882a100a89fc7350efe077a89ec08105d61044074913b83ba44e605c9137a2361dfa3b8c771106a1e5289ac13b00ee44ce3b5913190ba1d023b2c1dd024e1e0442f8764a25f2194422424581120912896c06502751e263c4820d22570d5c023822ea2531cec3cb512783fa17c2892c8671053218441451238f2e02e439d875e848b0c1c158423d847a00741225121841e093288fc317223b02e43d7911b90ba1d5a88cc0550145445e0608406a22b01bc18491138422097228fc51f0e45210603783090422097a39fc73f108144462d685f0a21f1bcc3919099a1321c5a886c0532151442e07c8330a21313dc265440189ea17b21ffc40101a20ffa883c203083d4416388814f06960e1a878d0f10f912ce610d821d0dd92cce5998b38a207053c1c451018136134a87fc6f50c9e1c5a87ec6f30e4943b687687c88f7721843dd50fb826243e6377834106bd43de8608034a1eb015c11f50f38dfe1c92878c8650f712cce2d08b329093212436b50ef8a221b32400c855100143b6432884e9007219440150eb877e0f041a782ae8f7b21543de50e986560c8c06b50e7813607ec0d350e583f2026c0d350e38db61c6a870c3070559437e18282ae90771a4425284ca8a3f1ae443188651075145628a80c30a3d085610a8213078543761df83c321b702241098307055d43661f183bea1af159c2b0812086bb1bbc1ae50d58632434e3c790d190ba1eba3e9c85d0fa5433e03884630e1a1182866c7e7219720d43b850c988c6431e313862b0dd943161a1835ca18703240678034a183085410b86ec8adb1c342b6807109e2118a85fc07109e21182405c85d101542f605e80cb040d42ee2f490b989de147285bc06b216b03e403d50b380d601ea858c12b046e00d22b9c5730dc615b2857c4ed215b01c42148462a15713b428e50a980d603ec03d50a780d613b423150a589da1182851c6dd0e35428610c82aca13f214440cc8611031427636e909b8d321c6a84cc84f212f219443150958dce1b8c31a509386261afa848c33f07920eba847c5830b163172846c39707422a22845c4ff0a063252249c4550925) (ReplayFast.packedGroup 6 0x4b961a183c2a5c70d0c1b052e186860d7a96fc14f25bb1c442ba52db86824b3a96cc711070d4b5e1a08360a5ab0624969c4a50b394b4632d8716a59f1c440a78386a59b1bbc38d52cb854e0f0a33ec69f0cf94b260fe841aa58f12942cb52c583121662961c6ef254d4b061838402a3d70c848f55275a4ea1caa95fc5f103f707ec0f580d6a573129495c8596a57b1eac3e752bb8cc21c5a95cc6dd241d4ade193841ea56b0a9c34352b386860ef2958c3270d990ece19e83b2a55f020c04092a8a55b214c41552ab8e520efa954c5fb0cfd4a9e349871aa3330c1c1dc91988fd3019c3f487e5225245bc005824ea54b020c27188149f1b006c11d4f5fa1ca035c04281a68123077409380909e4b0eb41ed4f239e4606dc7af4f239e4a3c8c0df8f8c9e4b06f40dc81c11e49493e07f924e9ebf06ec0dc8f5e9daf0bc417e8ed6a547072407f9130a54301942a58843219a050a94fc04100ca037494d813b253b1dac3a5529b8332024294cc2ef081e0f5294bc6ef04814a562ff8684a05f0bbc207875f0fb20f52815d02f2066121c815502f88e211ec81752938b9614942cb52918396045c0c7528f8d321342946c7090e594a2e1b6912ca5130c0c921833083bf024409381dea50f04741a1818ea50b03e4941c05321654a060de8373225949fe29285bb0b2d49f60ab855b02ed066e08881c30336063a93dc23d047e0d141af5279831e047c2cb5181857208348c052778662035428c52758db21c6a939c53d0b6d48463039210a4e31c2c3954433886a10cc376526f86e646d43b8824ca4db09d48f9526b89da118a934c40d2315499e10591cb0f1e0932932c34106b9011e0848046a4c713d4234526180da074406b525f8e121714397525d8d221a2a92dc36f225949661b791f2a4af006485952558d1e1a228edc2f3041e0204033916f0ebe46343d091daa40301b490046c58d8a1c6a929c2d90e354946007817ea49f17a4103524d83aa0ff2925c403080a0d241e1524987c2035a923c30303aa45d2922c5ff0d15490e34a871aa483043c0ab523f807601da91ec61308c5049e3a68780808f011c1ab8126a47710b42265239807206548c5522d89ea48b291bc42908c148d6084819702f948ce17686190d661a9a917c4f5245d48c604881270ece1d3a917c56708cd48b62149220a45713d423051d3a3a647ca914c7c50f29489e1b79146a44b0cf41d75223896e024a910c56708c1487e0198240a43b13b428b521b8d821c6a90cc4290ab211828fdc2ed0c321acc86a824e8ec71dac3b151f58a96050a8eec68b0c0e090a8edc24d05360d941d583fca3af14f43098468a3a71e543e283a2a3030bac8c08298a3a30dbc8f98771228d1dde3b591468ea303bc859417b821606bc3a7874b0ea2456c3bb8785225a05ec0ee8365075610241fe51c58e8a01da8c7c0f5098a029a3cdc429089910be04082b9041a1e6a216c42f085a1bb28aac0772266451a16ec2dd0e35454e1ff914d8e121714395513fa2521d2403b438b81fe145a1c1c3830dca0e2a89ac71507511d6e037875aa24713a489a50c980ce44fa3cdc2eb0f351dbe03e876ea163019c891486580ce4552430c0712191217e0d8914c8adb15b42b7485d826642c214bc081052d215617791c4909b020c8e9484b810647d22dcc4e90b71212617c91dc908b01a48c7484389c2454a09dc1b1027501ee038807a907301c48fd48378362475a41ac07d23b501de031807682f701fc0bd424d80ce093204ac07d0129025e03e80968533020414c417d80fe05f20bfc07f02fd024603e80908933020c24c445780d2115a128c06704a109560338254849f019c127425380ce094a0a1c065028504f6032813c827f019409f414180ca050224bc083092d126e041849a812701f4049429b81020a6a24ec083093920c642a884890472154411480790aa201a40dc85510351e9e43087a68f8721343e14767909a1d9a40ac85d23a11fbe42e88308fbf21743f747dd8fbe1f723e8c7df0fa11eb63ef87ac90132054404482d908620b2412c84310491fb642187ec903b210c40e473790ca1cda413c865104d208643288208fb71f6c41c48138fb6204a408c811106d1f1e40887c6901f20d440747c5906a1f123c2c8350f09005642f80148f17217c3c546d790961b5a39bc8450dad005639b8014a317038c031918aa42f0eb40dc82f507a947ce03391f2a28f042c0329146a35713b48d551a780de469a86fc08921bd438604490e0a42b017c85950a580e24292855c0fb215542ee07f90ba814f021405343618dde0d8212ec06f04b912b604584ac84cb01bc132426180de098212fc06f04bd098e0378262856b022415a42ad81120ab2157c089055d0ac604482b0a143022485042b381120aca231c07108c5055e0368156814b021405240a3810a028a054c08501510d7e377835e86c71bbc1b1418f810e063a232c07108c9119e038846688c301c423050c58dde431285fc431217d484e07d91688f371e6c14c518ba31601da908c6050069483e348871a8f57210c3d5520d898e1c6a8b2c69905c11e4e1b587928f3b45943ce520b8d32132a8dac1b900ce0dcc8da5209804600c4231446980e211a28e7c271239d47262eb91218a4a16723ecc8110fb11e4e17c8067037247243c99120a40f06dc8c2c36f0f2d)) (q (ReplayFast.packedGroup 6 0x415c2489058a0eb121c2449074a85711c423e847b20c950a67049427890637eaa12c20f216145b6179916ca4cf09ac93354238f161ec2a10ce7708da39baa0fc6970e3550768c6824ea837099c91154199a6611e469653f18e164fc2a0bc7e70fca432c8b78009027950562378e6aa8271b9c37085709cc3398472b54118d8619caa07c7f10f2150362fc860a8c7b0be48ef46398c7a1b8431c4f8383623e0aa05c6f30e4150262528684a80f1a6405084d2a7eb1c1c9fa5401819e009ca005405884e125a9b4c1b726d1500e1168610a8031a5434784aca7ff009c00b844ca17b05d40b9813121794ff606780cb00e201b42eb85250ae14fee12a877102854fe606780bd0a3a1a5428b4f6d80e201bc0368f6d06de4012730c2671cc14fde0c481a4a7eb01c4037863ca7e70b2c19653f180de01b41f9834907194fbe037806d06820e229f6c5a112214fae03793eb050e0a047e353eb80de01ac726827b1c894fa6037806d07d20e0a9f3c01d04b94a660d99298a46b102c137831ca4470bb4858514981c206ec0cb9223229248d29f2c20b27c70bec12753e1a186118a9efc5ff0d194f76317936ea7b717fc31a53d9860a086416790df0d1e0cc28f4c30923d14f5e2e68406a7ab03f420a82070bce05ca89dc1b3081a44ea9e9c70b0e594f4659c825c8fef126435388110fed47660e082fd23b14f3e0db810b02854f3603281bf0ebd4f2e078819d01454f260de810725154f1e29393c588721bb29e1c0bd017610ac02e8034a7830bcc12a53bf8236158c0ab53bd837a050a9ddc49f25254e8e9d186a6a76f1bbc84d4205840a4eda9dcc5bf0e554ede28785f0a76b01bc12f802b01ad4ece383872aa7631bd438b53af8e221bb29d6c445275717ec30553a98e160fa439753838886196c30552ed838e4ce2922c679224a1c827e5c6f30e2d3f260d381a500aa029a7a4c4a509a13b7e34f85fb25da19e24d8c69d0bfa19e2499c69901420b8a498c08b0112491243cc81b107d21ce43989b112664e6443c85a9126126c62d089309357059420f49a586da3f22470c8030a9d2256101841a90ef3d8c1b58f4890e73f2c9cc887710e6031c062808911c2226c76f939f13564e6c44a840713624eac4d24edf92ba023c4cd895d018e0314042802d00324e6c4bc844f080e26c422383d31dbd48e611682c09f9721cc4c985a112f13cde383872c92fb241c092889a92e73cdc1b78fca92e308a430849138b5a166a44ec08b010e166a449c1af247121de494887391aa21cc43b85a9122521ce439938311aa224c06380c5113a16a44b2939b080e25f41e989710b564e7c4ac497192fa022480a8972913b21cc9c188d5112622744b888950b56256244ec873270623542d48892912b022c042802d00322272449c08b010a00b400c88891106169c43f88951126227634893a8912b169c43f939f112a031c06280892736101c44e93ab87a640529c1c5a511aa168444148d5810a021c9c1487391aa23649d585a910e54eae0428087072623440fa813103454e7e34a939ea753113426853a7903a1efa9c8c08501120c9c9c85399810a021c9cc53a589c61aac9d1c8110ebd4e8677d81951d214e7e04580850a1a133a9cec5fb0c194e6e04580870b7e166a9ccc1fd034d4e5e01c8076a72b021400c808900561c6c9c9d29705c94e4634b82e2a71f20b43e7538d8116021c29285cd0b3d4e2e06280292242055a9c4c5c50bdd4e1e28e84cea70b00a400c86ef026d4486045808722414e0e0fa81a6a70307d420d537f810a021c9bec1f7034d4dee0428087034d3b060cb8ec0a6f30c1410c825ea6ef0c049b753759586110c5595373843e0884376537181020bac3af536f8422097a3f1c4df084e115c3f1849ca6db179c2eb536b89c6109c30f8456a6d3042c8ab53678106138440a536585f207048b753638bb616da9b0c0f3059a029a9afc1cd0772063a9aec6fb0e454d6e07e9359838e035a9abc0fd26ab072406b535385fe0abc198868f0d094d4617f82cb269f084c156534da69a398413a8ff6a69b0a2413782871cad218e431884ea68301b49a0534b8a4a4b12307c5fb0c1d4d2699c80d7010e0f0a9a3c4b309623a6a9a2c6bb0e7e215a9a1c5f90bfa303a9a0c0710ae54cfe07f80f11d413c0e17682f11e054cf6271867701c212cc049874b0fbe126a99dc6770d514ce6044830701ad4cde3488686a66b041c0858e8ca2af01948ab533380be00d2998c6010e1e1bb2997c3250d320274171479d85d60c5c3ce91b2a65b0bac10682b905314cae06a80c32653097c993c01d21654c9635a831ca647072c08b8156a643156498fc4f508cd4bc627892f0a2bb06c48ae8140a63b07341dc830707f94c6e1dc90e0a633100c1db924a866f03cc053432f866e0304197501585261a7c80a531787ba0d241de5315814206aa987d30f26224c4e53a865917654c46331865514d94c3e5e1930d94e619745d8530b8606101a984c41f248e17d2983c04f21653d0e1b68f42a60b17e430653038d421c8a980c6231043208440b52ff82620d7a97ec65d0e2d4bee2928598a5f304440c752f78d3e1c8a97ac30708094bce347871aa5e310c423152efa48e106a976c60b103620aa228c22506b91126224801f08a14bae07a80a6a5d3111430552d18de64b42973c4a524fd) (q (ReplayFast.packedGroup 6 0xe3c5fb558587362b8aac1ca75072a2d62ac0c39b13955556286871b0dbe1b641de955500da01bc06694f6aaff0c9c17184bf256155f6080841caaf71c2437655798cce193c57355778e1a18fa956c4eb0bd926c64d892ad2a8d55d61cf89b6aae70e4c1cf8a88aae30e7c5435521aa4231f2a89d4c916dd52dea5b95132adf25441c9890aaadb0734201556b99020e6c57c55698742299aab3c39d073e2ac2ab2c01f0481558e1ce956187262f4aa6bc39d29ad557e2938034aabb2e3caadcb65072e2d2aa79d4f316d55566a9f8b68aaaf079c06b554f87e6553aaaad1eb0d99554e2c48716aaa31c342b5554f8e161ccaaa6c2690c45552e383863eaa930e7c57b55478c964ec2aa2c6411f95550e350864b221d550607f851caa7f0e5c5a7553d87c61cc2a9dc6550d7554e64149537907a1ae2663c6fb0d421c8265fccbf198d54d60808334aa670fc41c34cbf8d4232faa98c1ed083533b634f86a319d954be34f86a3198154b629486ecaa5705242ba552994d6549e1cc8b4eaa4b0e74658552380be1132a8cc5f10e364bb4a8c552187360e7457a551f874226d2555c399155554764da839913b5546e2228e00aa331b7c1df5483a90605d2a8bcb6114c329841cc8b44aa2b47bc20c5513873a54461c78924a96b52d4472550f8312543684e8598aa171a7466255098d3e195484c55079f961c5c37b8b9eaa0b16145c9550388c218fa42cc8590e2d54068518598a9ff1a7c88754fd873a24eaa7dcc7d29f30e3c60f54f787121012a7ac86b233519f633e869f105a21ac39154f3872e2d42a72c2a3031a5392a73c0bd013a539c01a54f1906220aaa77c50d29db080c2f843bb8d424d721b4c595093e1284147808b092a06341dd83b905461c6c36c872f06d25396a5d80350a1e02742f884d301fa53921b4c6d900da01bc03888f711f6240c4758909071a15d42fd86f311c623bc33f8523105620c41b483671af953ae520839d141d53a6658839d189d539e288832909a6539602f82e6a9c733d41ce8c6ca9c30e7463454df8726300aa6eccf5072630128aec06522b9536e30d9098a9b30e7c55554d787262f62a6ac3270831534e10c83050569534606080bf056a00bc0c754cf87262fcaa66c111026d532e4298716a9930e5c5aa54c796e22d5c1cb8bc2a98b128422654c38386081aa60ca33072627daa5fcda51c4e177c70e54bd92ea0e4c48854bb853e062c06b54b994660e7450554b1a3621c8a6d1d4b10bb6178c6d154b791ca240ca5ac39711c552ce1cb8b5aa96336842ef8e208fef138c3fb547b80be112a0efc0dd03bd49f60e9927ca40f09d490353018c864c029c9c719272550c637d9430a46b0bbc91a518584ea4612992c0ed26494d960339364a6c7136c9b1514581d24512950c1bf25413c9617a8f24a4df0be493751fb84e647ea8e7c2ed239d516627b947aa86b1a4ca2c542b808650d200ac0670029505623e9414a0eb50ac83a54af837605fa9adc30326b54db60e4936ca38304048e0529b80824a6a945c1bd25150a5e17a829690ab03a442a484d89c62132425c4df109516e60e085b8908b0bdc422484380d2210aa38c05f28e1125e26b8496a8770104a1d51e983a247a2a56c6432609493e0e4924e8277019409d407b81f201ea41ac0db1069515e31494568ea301343a850a1860a4282a4ed49d2952029aa55c4ad006610dc96282b2a953007400f94a7855e035425654a58e561cc437183b90b31528e0c4859aa9430624a4fc5990dd60f0a1d9c07f01020ecaa4ec0c101860abc01984aca43313d490c549b861a1072a4cc22d058d436637290d8a92f0d241c25495861a107aa49c6f70e2d0b1641787ad058952461f493d28c9319241149304a91f0c04131548d805e006c120548b84220982a44c36f278144fe89f8252a90f1bac1c451bb80a246eaa42c343077d520e9208176a90303d405453c1841609a41264f85841e4f02760c9071336226c4ae8125088e359275bceb71d823e12a3fc7010dee1bf4687547d8cae51e2a3dc477288551e6332866115d951de6618447193551d63b88140a8e7082c17c824ca8e30b2ca37c213047d51b60e792f8a8d7180c01a50998de6426439054698852429224bc4250962125aa33c3c3080d437e10c90dea8cb0be41b58864a8c7038c03b5271880649c41fe49d78d2218142518684939b518ca3289cd0456275aa32c227045227a2a31c9b3138a08b44da5461865a1a5c19a545f8076039403b5269836649a2a2ec6390c6a0e043868156a8b7516c627857d18e1516e2bc858118b1516615382e0a60317e498286a12601515e37086db0dce2ce4a2ac30104bd514e02c80a2a8a3007c230497f92fe258c2c0895e92ff161c2be897ea7c7187c9f1544f8dba1b642ba541b8416506aa26c791049d512e0d880e922ad51261b2931ca88f0664048c0dd012143368668456906f14f441b544591de115447c4eb78332064c75b5443a886120c2449072a88741542479058a88301c49ff8e0f287f12246fd543d80e2005c01292971b6150ee0cc943a802b02041078014a8770374049514980924522a1cc07100de1c3431d541588ea5052a1bc023002e04daa1ac2bf01291cf639e8504a867082c12654318d421882a17c0e504e20bb440a91570e82000c03b542d88f212147345075a0ea) (ReplayFast.packedGroup 6 0x8ac52e49d386d21a5c34a89fb0b4e1a5434b85a913a552a61b486970d2a27eca545525803a469aa54c5a70d2a16a44f052758e1e022ca7293170b2a52a49b9958f006927ee10f94a093ab1b8c397496f8b4227ea46bc39d14050da693a83689123092c7e844b99766191c5dd436991ae224425c836912de14342f695890aee28d44ea8a2f13c628ac11695d5103a215c36486411f9628ca4b7c4951122235c4b7958929eb28cc1cf89be92df2e2c4f18b91170e2e140c4934b294216645c1828f0dd64aa41df882d078e53d246bc8910972127c1b495250a1a17b42bb85f10116574caeb95db11ae577c11695dd12de570c62a55dd8a1a022caea881d10ae1b2436686411f9625d4aee8c58abbf14342f889672b86314246bc50d0be2235cae18b16abb714342f888eb2b862d92aebc50d011625ecae18c5aaba7574c1ce839b1595574eae98aff17162e1c5c786c90c823f2c42888192baa08a453355d397220e74668552586d22244a9295d30b4a32c4627871b0db2575c1c98beeaba72244abf5525aafe1694a92557f8b4a2e12aa2c34914271c3c1c448918b5212e424f84a106d22244aa2850d0be25624abf8a1313de27641168a4d0a1a022caea881f0f5a1b3418682c9011a134c22680172bba2852abfd58113dd551644885a92b12539e2d08a409427562452349e98b4233d2448c5a90972127c04589e929ce551428685f12b1222441ce95c314255516ac485a1147d539e4f485a90972127c1b4808b2ba6576c28685ed2b1215dcaef850d092a5514a73822d2baa207442b86c90c823f2c1c98a04aa8b55fc11695d5102e2074413885725520a3c98b86c92a8a285aabfd57f13a1577e28685f11422222cae155dbaba627a42d483692b12576c2d0839313f5576e2d0957f141d574e1ce89e98b5227a4ac489ea93d316a425c95db0a1a17b42bb89e9092a574aaeec1f121d1576eac495d98b42279aae9d5d3275927a6ac489e8abaf4c5c1ee958aabab17ec50c860caba7205c40e882710ae4aa414794a10d9255144f855d1813607cc0d355cf8e22053c2b755c383e243a436655b18a1a17c2ad7d0e9083d56b628685ecab4714343645595ab5e2dd2ac5d0df292d4eb632d93acaaff4c5c1ee871b21be1b64a4b555597561a8c5d155198b56321aa87c5ab16ed12e693a84b8a9fb169c50e54f78b4e2822a5cc39716d512e625c94a129fa53dc4f194b9262e5302a5cc4b9294253dca5c94fd897253dc2d58b772942323c1ce95c7262e53a2a7bd4a10b4e16a44f094a10b52169c51285a90b4e53f498b9596a9d70e4c5f854e987262f8aa5dc39d1885527e5139239143d4f1610185ee886f10dc9e2549d8afa161c66952398bfa1a8c33c4a198c821b2225cc369092a0a3c91c94bb29d2087c25c8a2e843f527ca54949d21be022ca558189034e035406984a7218616640d490eb043e1b8c0ac81f529ed12e64ea8a19145608b4954882b105e206c3d6860f09720b1aa5dc1910b5657145918b77190e323c2fd92a9045a20ac40d865b0c1948e62d385a9297648e4ac48a20a97756245125239892a0a3c1b4949d0b4e16842d494bb255220bc3d694eb2a1e5624aca89d3061a48e2a87d49d2952527c2d385a10b5253ac86f808b29fa52ac0c481a701aa034c25390c30b3206a4875821f0dc60564a7b54fd8b5253c62d395a0a9772874a5d8c92a9d72784a5d8b7aa9d30a3c24a8b7717162e1c2fd92a910562e3c40d9382a9cf0e4c4e754e586920f741df54bb83124df2a53c6e30b31527e0178031294d0da693a836894531b643954369ab46127c0458369293e062c0c4957f2aaa28a464285a529713216a748b84945316842d4808b2aaa53ac4f34369ab46127c250959901160a7c151950f29ce28a41b485a51466220406b94bb2b160f841f88a0b072e27da1b4ca292b46022cacc84a10546539c24f94e5190a53bc1b454e592ea32c4a5d850d2a310da651495a30116566425082a329ce127c642909d0b3252eca7e8368990b0a7c147849f011612546598963170a32bc37980d72976562c2cc83f10a422fbc19d8cab0bf653c49544a29ab46022cacc84a10546539c24f950f0b4216a46428a290e361b742cc94bb29de221a642d5990546539ca878a41112e1434a729518945316a42d095a30116566425082a329ce127ca8795ad213a1664a5d8369073a21ea50dca1b190a28642d18a28990b16942d58c849437169c2d085a91435568eac495c32b62568aae6c0570149570eac4808b2b460c9c38d959b0dba12b42cc8027077252ec20e80ff2561568ead195c72b86572e51995c98b56323aae3cc430b56282aae2cc8b0b5628baae1d5c3073a278aae1c5ab2b830e745bb55a38b4e16a4ad189e0ab7f558c5c7958718b1558eab1955aa97352e44f155bda74e0d62addc38f181156e632293b0ab6f0e7c55255b589d617c2ac2c39d2b0956ce3518ceeab630c9c17082e300ae029407a92b0ab5f1a8c5b655ad941e0e744f355ab871e2faaad4c39914c5569e5b18397169153661ce94d8ab4b0e6c55e55a394120e7451255a1873a2822acfc39f153d56761d08a64ab3713ac36655998a5a06342cc5595944a5654acbc39313e956561ee8418ab2713ac2565591878e1062ac7c3492661563621884f10959562e2cc86eb077d56260c49500ab0f)))) (q (q (ReplayFast.packedGroup 6 0x62462e86eb0dca0d24b0992c50b3a44842e585cf2b9203340608cfb095a563400f962b014e069cb1bc1672ca158b63889102abd71a5426955bb8b423212ad5c5272661321662e8cb12b5658ec5c78c852bd22fda642ccc919a217ec0c495bb077e0f0437586df051e4b142d685a3224a321464755bb831225d44bc83c707c20f7c2d18c8f21ca035c24f93bb0b3a32a4290965d10d2466a892c69f0e42449433d55ab98ba3344658963b171e316466489750312168c647838f17ee0d241df83c32b4e0f1c1f8828f21be0884ae89339093e1674a5186e30b5a13d4393863f0d46330a62ecc5d2b5656ecb208ba12c5a0e4caf58c02ac5b3174add95ab2c8253845d055bbac5a56ac62e85a118a259041ce8b86ab573174ac5cce70b4232ea62ed5a918b9561eadd8ba8a9eb2c7ca7a8b02aac34ecc36592470d91556ead58b7eaa7f1f7c3a545d58baa1caaa2dc39d162d338634a84d0990b490c6664c5dac5a3172636c65d19a53176b208ce1190a3174636839d2b1659046708c8518ba54fc636ccf5167633545d4822d18da562c6044c6d86761c143dc4c5d990a31c458c8c6d18ba2da4116945b0dee334c3228c6b1e6e0fcc5eb833b0f7133862d0964119c25584ac5839d2ab555865c781892bca561a670cc59189a2d9458b8c5528b61bdc1168cd30c8a314c79b83f32ac1334e38b909f273929761168a5c93170624af88ce921ca338c4c58cd32c9e148c37186e70dd60efc1e183c707c2437c99c8723093e219ca51884709ea17f431f8ce08f7317ec2918737102e1ee4307853906b157f604f81aa99f7062425095fc99db33b4b1b8cfaacbb0cec3828830acb7168466556598b422e42b2bd17d2739297652e8b048e4f59548928726acab17ec33d42c7845a0b1cb29939caca305642b855fdaca257f210fc189043e166ab09c189258a16748759612aca71eb440f5651825e027c0d4564f83121674962849f21d6175ab26c4c1034d592e43c86beac730624b1c46238bfa1c0c34e824b0c4559263239304ac8f10cc2345645a5d64a8c0d3563b831258eab21c3a114f955ee293957aa2131254884564186864bfa4f4c9e9199158fe29386ecac7b125421e84caac770d0cb1cd0dd21894bd61e192f5077d58de34e8cf0ac6b16842d18b7696f72e142d38b7aac6758d4b1947218d3e1bfc39055f187c657c2b1ac5a10b46323ab19ccb10b4e3252b18c4f3095958be1c78c64abeb084cafa562d87c64e02b15c1a5035203c405355eba62e437c38595eaab5317349a54b47968e0e5cad44b4794be0e845a34cb38b1632cab14c5851811589e5fb8391159558961cf839314fd588e1c98a82ac43162c627561fac3e2ea42c28b8eac3f162cb0ec5891709586e2c48beeac33585cafbd5f7071e0e445575617873a0e7c1c98a7aa1d703148755615873a0e7c550561389e6175a9c3c085011602ec0649386ac1301ac03681748043021c01096008aff58242c2858b0afd58468408fbf0bbe4212b07c02504460aa406b5609ac1e1624b04560f9942160c658560d88c218e2b05c0870056569ab04c57b19a915fe2bf8ca8ac0f1bcc37c86f5183558162fe869d0cf5560eac18b72a6230bfc0798330a61b4c4498656038cc22ef293ad27516e9426634f9098ac030efc1e080892bf957fe0438089078157f61a78351006957ee0438085035157c61df86e52be5436686c95f0abf30f8c20d55f795160e6c5ef55f585fe0abaaf9c3e30e5957c61f1872eabdf0e4c49555ed885612b2a05c69f2815458e0329162abd70f74a4b55e987ba4e02af3d5bb07260e745eb50eb81a2075487555e586920fcc1df55e386920fcc1de4a3f947e16842d28a2eab170d241f9870b2b1528fe65785a9147d578634d871aa8631154a1855df87ba106aaeec0550145576e3d38850abaf0e745e055d5a16605d236ac6d506b1562eac583bcaba71c3c30186ecab93101487555bbab7631c2aaec6e70dc65572ae2c3a114d1570ead386e50c7e53a486f83090781569e1e183bf060e0abaa59d4b316e956861c9839f1509566632d858b0c1a565e84f8716aabb096431f554f8dd20ef2a7ac38f161953c61a483ef07792876a7885a30b4a2872504ca09188a16ac5074a098b46169450454f1992616ac51d49e7a9e22dec2d589e6a9e3168c2d289e0a4731a8c91c912526b94ac634b92b0a9d3097431f54c19b5e1c6aa5dc393161152a6536839916a12c3e1c98b0ea94b0e746395275874229da4fdc39d154d274e36c86db0c690da61b4869513a627ecaa794a10e620f8c93a94c113c549d6aae95c90b5652ea4fdc9d306d21a5434b89fb2b8a52941b486970d2a27ec4e994f524ea0da44e985ab0d2a323a93ad4a513a60da434a94010d2e1c64a5485ab2b32546411694bb29d2125498b9275051e322495486451056206c98254a98d2e1a542d58b22a94b0da434b869513f6274c5bb85ab13c5527e2d489ea93a70da44e994a10e620f8c2d4949f0d2a5294512c5a71449529634a94f0a9435294a50549f8e620f8c34a954f293e169c5bf549f8b4e569a4e9c3690d2a1a5c4fd89d30b5228862d38a2093a7169c4e994a906d21a5c34a89fb0b521a54acc8a25092a1c6434b94010d2a565c34a8a1d045a17ec50f949f1056206c30686451449565ead092752b2d563e291873694bb) (ReplayFast.packedGroup 6 0x2cbc60583f1161d0b160c483c3051e130418982c7058a2e0258dc65516422dbc63f8b1b2932576c7e54bc58e1e18da5bac39d17892c8632a94ff16ea0b1c59054cfa9ba5384a6f94cea9c30e745c554df8caa53fc5c882c7166d53765b28c5718aa2c5c32a82c6a99f0e745c653458d3e4d147e548018676200437586df299e1c6ca5294ab83121674a0094aa8e4f048c39354aba73207f496285c10b7a56baa52c6df24861baca5594a4a9af17149d954cf90021b7caf086df0dd60cec67d81fd0e3652ee0c4964d0b3933ee37594ab06921bac19d8189258a16742e0808b2b92033467d54aba93a0ceaa52c3490dd60cec0c492c50b3a170404595c9018207dc7e454a18b4e2e2aa4ec5bf25894d2e2dd934aa92b2d0c1168bc2a8d72064a9b5361a6fa0cea922c48f1a4120062608801248a0624954c33b03fa569c1e181a7003a4d8420f5245831243d61e190f525ea0cec0c495a7003a58ac1df83c3060e437c01980252c16087c0fb85bd2c8a17d4256815d0b3a1b8c1c450f58676034c2e094ab294543962218b76900331744008c7d03120efcad383c30552302c1f894f925fe2efa400c82b10013396b2982c890571a5419d818921ca0094ad3480199ca0cec0c483bf07860a3c1838c0b0b8207ac96294a3034a148424a8123255220ac40090eb888a14ea873c6fd0dfe3002672cb3518b2339466650e5831256241df83c321ce16f42e0933899cb0c4c162c33b03120efc1e1828f060e302c2e081eb2946069c24a808d058a4aa265bd4950d75324e2d6912698bb06241df83df07c2302eb05833b0312569c873802501ae127c2de94a29317111432f89708a6b0fd4396450f8a1e141c06b44c1867616fca5043ef87262e8219dc5351816339c65b85351816317467396391742130419d965d07dd13060c494e529c10cee29a8c0b19563174b0986dd1742169c6498ce719d21bcc6718c0309820cec921898b0d3e339265bc3430692537c5d04c0b8a6a302c642c5a1196d302e2d08c0b06920d0c642853521d5321e10990f49817582c6058c850a6a31742d085a3197a321c0c4965d2c2643741df95a7078643949228ca30dba1b8c37383e121be583c2d79243093e32e4a5190990c9613d43208635196943aea758b869817321429a8c0b18ba0fbc62e8c8521d6168429a9245197a328c0c496130de616bc1df83c30a421b8c1e390df0e4a21a4403854f02720e22922d49d0b02328a64ac5a118a1302e1a48343180f535ca794727811a06aa29ac72706860d24a35853529ba2e9229acc0b180e3214a35872706920ce464a839317de14cc29a94a4992b1c9c6058c8528d60d24a5d4c0ba8d61c9c1a18c85069254a2603cc95190a3174a35872706921b7c37592c50b5a0e4c5f78c0b0b4e54245f29243180d3256642946b0e4e0d0c1a48b4f0df231745d585fb069e1ba436f86eb03124b142ce85ad092a54249228ba7192a5552a35c727069251ac64295a90b42533aad4c72728d60d0ca71c5a11715529611695bd0c1d51ae393946b22423214a5281890dd616741a483930b42168c4888cfb17c55296a3591212b52062439386eb0b3a4d2c1a186e5294a15dc9fe8cfb2c695296393946b269616b4ad48c8506861b7c2d096351722490ca848b8ca8d71c9c375946b2c9e1c9aa35c1892be2584a968c70d0dda3016300946a8e4f57443938c8525a252941c995e918095296ae8872729c64b469688c850e4e0624a7295d1073e588a968cc5d190a5744393818907de0efc1e183c7051e15fca52891325a15876ae98034aba31c9cae892ff1749574639392ff190a5874ae843ef87de58eaae8c72725fe321458095d10de631b453555d18e4e3174b1c8baaab6700cc11f486d90da153a636c22918d9449609c83828e4f1c9cb2e9124ab330bbc076911ea24b1c9c64295b325fe06241e191250b420624a729624a8b70e7c53f51258312539462e96130dba0a3c2d0963516962e0c5c592430b5e17ec8928b8c922721444278829212e4aa487e849512251c9e39390eb07df0624292934b077e569c2ce85cf0b960fbc0128033095a57449a44727ab661c9c64295990b42516aaccc6f3045a16841ce8c550bf65662470c8e1109d1c9ead990eb0e3a4bfc0c49613077e1b8c37383ef07e206241e190df051e569c01283bf078e1684b1a8b8b170657442d793490e4e127c351859b23da2e22875d5b30e3a43acb1dc1892c764d2a875d5b30e3a13060c49613077e0f0c97a86dd21d6071c2cd821f034e130438d565dac16062486e95a70786437cb2e563b8b9e4bd2ae1caa1072e29faad9c5a12b652c3e5878b04ab7729dc1c98a8cab673174ad98c850312539486e8bf9072643145c854b3a9660e4c1ce8be0ab67321462e85a10312437462d90c5073a2e42642cc852b153256921958d2b85321664295bb2b661bac4c98991031216742d38cfb1929563eac78816ab6756ccadd963b1752317467e8c85167608b44c98cf5031253941e190dd2b4e302486f833b0dfe59743dc8cd4ab6756ec6388c5d19ea58ec5d4899319fa32140c4838f077e0f0c86e95a718120f1c1f8828f21be08842d38c952ba2583c24f859d294616b427a87272aba56cab2ec1890786088401983bf07c24d2c29285cb0b3a583c87284acaca32f1c641838f1849556eaad8c4aac9f)) (q (ReplayFast.packedGroup 6 0x4fb24c8c17502e607d409b48b78e1201c40368525116d245e2d68862916f17342ba4887910e22da479c06f00da1ba43708388910f26441cf839911e6245c87d8886a82f5954112828f05c14f5634b83270d95258e38793ee910f258c2d48886a56b1a4c95a53a58e1e18fa9c1c53d12fe25d42bc8990a6d343e412053018df64c02992c2f126493c960dc8f24a39f0dbc8e753438d1e1a1a947c0a1251d4a6e06f942a9e931a447a4512381ba4a6a864c2fd224540be0e393d4983b020c9d24c17836640ba14ac2952191303e032941697ff0daca394bf38f2a1d1c03b8005049d2fa603f93689243014487b491f864a0c7c06b47dd8b1a4e22209d14d17fe1f7460785e517e6104c28385a717d1104e2098921123e1cc4b438101083d303e2098bff0fba248448f8c17181e106a60bc4130b9217ba607c3ed2d0e03eca414bff983e2f6e5ed83a1150d2c2e091816c90b7055c1a3835e8fbb5a14209d3b9082616fc3984413878e307cb478bdb0e0e305c38486f10db2076438d84132b723072209c64b08262ffc38b441390a2216c40c87dd08262c2c34c8c0f26864e0c5f444138626104aadcc695181e4d0c5f48bff2b72214440c9382ad1f07f44ffc9ff0b522fcab46c49f0b2d5a2e93c859aad131cb4b43c3ed07d6035ab42c5bf0be12ffe5f9857d17fd32be58d85bb0b12162c657486390c63f2ab41c687214218fab40c08501161342b3fc08701161672b0bd0751cda585c741552dab5254b2b3ec087011603148e4889cacf7051c1c45679829e573c37592d8abcf1b8c37281208043021c04480c5018e492c01040ef81de029a7d6c16b03553e9e7d3902708223eb2aacd5e72ab159de37486e1070d58fe02081b3012153860fe81aaa7fb165c2ce9293039e035a7f7c70f0c753fae9fe94e09fbb3f747f58feeac274484b0980349883310464141a3838e068aa3fc7112c7d31fea3f8c7eaceb071c97a55a5ab4a2dfab39c4f72221567eacf8b62ace30844b1655d7abae43aab30c34126610b0614982c0961f16245875063810e02241e14fd7a0c6412a7e9c08b2cc13b660ea83be9da316845664ec79d8e404476c82bd1fad3b1e76382b9057e3b42763cec705763f4a7f5c71f1fd52c6658b85a1163159be27785d6a0c7418c38f9066acdb1b8c31b566b8c72286485f4ca5830e3292b34c2ff0561583650c960caccb0354b32566785fe0ab28dcc0d123715996061832cacc7084c1594f8d805e3e32b30c42b0069597e083813cacbb0c9c1735653860e0ad2b0dc67705314ff62c5961aa6834ff49a0564f92ea16844c8564d829e58b496c96458612097ab1dc4f508c5310662083c9184958e653f85a115054ebe1a093aeac531284265562181e61b32546c3a1072e2a32b0bc46f1ce5584e29681872c2658c42ce56138b2e166425681872185079e0c18598830306041f881e70296075ab07cacb0b0a2b8aaaac70f2b521bb2a4cd4992aa95786af08c58ac1719dc3fb5607904e19eaafbc4292b7929e65478a7914f557862d08c70abb72b5c1cd8c64abaf1684ab455d1aaae2d9cae4c39f154555a6b0a956916c9571608d86ecaa5b1c44a96412d825a00d2adec345068e00d2ad4c34b2b5133ee03780cd19f5463e02c918eab6f2cec2c28b34a10b421c827871f210956a61a68034ab2b13bc28b55899c7a152c73b55859eaa152c81a4a8f879a0f4c5475583a042413c1d68f96aacf06740cf8176a85f019ca175557873a5712aaacc2d07a62f7aa67d59516dd43ae87a90eaa4eb060c0f381a495fb49d4ab38afd0736320a659d4cf0b1232caa9bd4a518b1548605084ceaa13053c1c154f982620d8aa79c6eb070953ae96f858ea9cb587ca6f839d071e5386b148bf6a9bf537462c858518e153762c49620a99f33442c28cfca97707dc2f954abac0e1c5a7d3c40b081a3e9aa52cacb07362e3aa4cc3cd07962f329b0c36318914d369a6828d051209dc72641138226045437650e78de6439a97ec1f32aad4aa656585a7157949d693a8bc6a4932d6c1cc8a76a1eb5614adb8c70a1d72ea453583a116d1317627e8c5c99f701b406584030705336e04c81a6994b14b42cc4c7f8dea336a624cb4718913176220858520b93126afb958298172dcc5e1831514e92d1eb0b8b46970357bc4844b7587be4922260c50d09812cbe10f8577067607dc0c481a7165e131c25f8b41a146244a597c5f506752c86433881927552c6e2c4858319492c3e2c18c4c897b12f438d4a198e1a18da33fc28f0cfd244e0c4859c8cff125433f482b818202fc2024801aa422efa290c22d0456296a260c1f70be90b1e285851326910b162fd8678843f0cec10f82c50dd61b7c38d94ab0676087c16286df0e361bac0fe94bb0d350b1610f818918ba4aa210fc21f294a087c36f8cfb2bc10aa6379885114321c5a10fc4c1043e062441590f4843f4bfc400818909820efc1e19361078e0a3c04694cf0b4e087c1548b75058a214448987a7177a52645a042c58de64bf41ce8a72855306241e195a705520efc5b88c4918160e4c1f88bdc843f0cec40092ff031213041df83c707860a3c9b0808d299e569c2d382a9004a582c32a8b1b058a575c7e58851109e1ffc84b90fd0b5a4b14a51821f0a42127c0fd81a5024643aa162c65503120f0cad382a9077e0f1c26094ff058a) (q (ReplayFast.packedGroup 6 0x595c97b56cb8d2617fc34356c9854e0aac11f50d98392070c86c492b861a24aab63c63f2d820dd437656c584ba086c1ae56c38ab242fab60c30927a15afe0898034ad7b0f8c20c546d8b3a51b42cb56bb878e0ebab5cd373055d5ade1a2835caa5b54b401a564bac961842b5ac4f325293b660e78ed89fef1c1c31b4e619fee39847244ff79fee09c41358fd89fef3f4413e8ff6a8470394175820d007a0ae413e8317284608bab47d66104fa5a3ab59ca3d0b4228b2436c5230dfa466c2d7857910d903be02680eead63015c97556af859e0cba9d6d3ad0b12565ab56c3d3067e0ebab55c5ff26855aa61b596a785f2094aa79c6e329e55a96108837b2d470c2412e56a189da119ab4fd69f05120a0c13b8fc6ad3f5a7c134827b1fed5a7e7ec826f1fa134feb43872e9a7b34fc6c581991a7934fe0cb81931a7d4bbe03685f50bde107c97785f501f6495ab4ec0fb214a5a6e00f90b2ad333a6c2368e9c8cc7198cb4b4d0195da29d41168a5a95cf089c1148bb28cc7198c6808aeb0c962b9a680c6450caa2bc2331c6510cba198c6805697a8762bb432b8af8a877199432f8d06824f03740cc943b024e0792b30c03d2cc15a561388bf2ad2700e40218e48a4f307341dc9278ad234dcc870568fa38e0c5ab38c28d00ed598613e8076ac9f02fc0698518abdb13acaf643b1867e0ec2af7c1cf031d56e61bd8416a23b0bc488e93248f3b083415c879ca8030bcca00559b9d2e3a442178e94ab3303e420f50b5836242d4896553b85d60c72799c36b1e6554e625d859c9ff70dbc7fd551584320c1412e551181f20c0419a54db89e210c423454b5847a47fca26c34100b60d7aa22c101216550ae00680132161505e27486aca8030054a2652c58d2e0b82956c5bf0b314aae2de92ad0b2d49b65ba951525652d8e5b18bd1073a2d225b1c39707262d8a914c30d0d7d47d60a78174a343457cad4962ca1db43b4596517dab7a00d4095835ea2bf180422e863aa2631c2c8985141868259c4b265131868243e41f491a1070d43b632d8b2888731b9c2cc859d087258c2802c7090b9a1caa7bec6eb0dca15ba7b6c6ef2cc13d1634f946b27390e961b58bff24520e927a0c3e5083139d632a84450b12184484f92ba90f321e4a9d4e55ab361a1271dc4db0382566265bc05d2475261e0f683e7082d24e62558596925f0eec8be94ac925717ec40e882d282e1832491c69f0de6106c1e392f710d61cfc65b4679aa7219e248ec05f1fa5246695184ed0ad5243e0e1808701fe457a47fc1c3031d23de0e3914091a718bc856487784220972418c36f24d9201e07d806b03aa44c239bc089060a035a110c2b1055a0884342461d837e47d209dd43b253a04ea30ac0fb0bca565228dd68f110e01b40358023002e163c0ba8173026e07d428d85a11275146e1ce96908a0316844434371910e140428d858706e225fc49d88870a02146c2c38711072e244228dc5012706146a2a6c6e50dc6062495592c48a031404b27451b86e2254448189830e225442280c3710a36239428088870a9a24fc2d789570e1655ba2a6c7112add146e1ce8501110e0dc4a5a87110e165a5c477450186e201bc036851b073a0e5c471870f0e160e0c47c85011211146e037806d11ca0e4c485870f0e160e0c4a589570a030f1c327886286e3593cadc897f0c3a05e4adc85010a360dc4443964f0de21534a158551078e0f7439288670f9643442d0892e8a9b261c4bd854d0aa257ba2a6c5230de20f1caf7870f07ba267c49c833d21a21f34429880710621c5c30a854c8c3b033cadc80cb0a02175ca53455180de01b41c14501910e593c1b895b90a02154230dc5a10b4a22022a8c7070e16151442888190db21c6c1c9891d0aa2234c2d1890f0d2a248c48c822d2959154634c85a3121d15260c785988a031c2c44385810a01146e1b888872c9e146c385942a8a8b43fcb49451bab72146c1b8964f0dc6221c037806d0b0216bc1c9892b0e1e0e0c4cf83c707ba24e419e85448a8f16844bd45458b5a16640bc90ff21da0ec228dc3712c9e0e7c45a4501872624521b8c8872c9e56e436c86e3019e02f4038806d11de160471d870711f20dc42d685490a8e15142cb871b092a500447f89b111f61294474851b0a023da22a4d5b911de221c71d870b11c61c1c47c964f0b021bc432790ff08aa215c4278825100615441b786250bf223da1b8ce3b0e16238cb2788872b7201c4037806d06e2152480296951e811526adc8e3b0e0e51121b8c70b11c61c1c47c88ef0b021bc40368e550c3e186c38b884f06e20dbc7be43718e0e23e430e870b11c61bc443b854906e21cda43bc7290e0e23e430f870b11c601bc03688769cab1c2c471807100da3db4394836f06d63d6a71dc8872b7223bc06780cb0bae24242d78e3b00de01c4802806b1cea09d44504e3b910e56e447789090b5e033c06585d72c9e1604037806d00d638ec72a847d10c60f1c7a2838311c538ee378806d00d6536c47c870f11c65a642a48e3b08fa238c7a28862a9b7187ca6d56999e8a43f41b7886cad2f16bc48456958e523fee1b68ffa9ec711c482f4f3f80e201bc0368f631e7e187c7ad4f4580de01b41b6836b1e892646011801713215a4e1c9891cab73221cadc96918b4225d2adcd5b92d1f221c2d088eaab73221c388942b8726) (ReplayFast.packedGroup 6 0x4faaedcc130cae5b5461155cf80e24ddc889845f26b64b3aae4ce1d1b7634dca8bc47709065bbc70754e988ee383a989c97f087e28dc5d6816b146e0e7c1c9897f087e2eb49898e1d1a6e039c91f87410ed65c140b08d86a62728dc1cf839d0726485c36f865b150a2a9c20a92ce975b0d5c7118e191b6e42dc2478d3296a31bbc32d864f175928de21f897f146e485a52fcbc314be2d4470e85030b1a2ea25a8c6ef2625297e3778bb30cae388a51bc7190dde28dc53a8bb314be16345d4865f1c3a140c3648bc294bf1bbc52f4a378dde28dc52fce232daa4c3a51bc0fd0dbe1c643778a3718924b3c18186c9066928de0b5858d02c21b7c3778415259e589451b8399148229b4180825d0cb6111400e8033089a381251bc6ef14be2d3c5a8865d1c3a34dc281828116ae28dc6dd5217887e25fc36c86df0dde35f45ca8b9d14d2555c32e839916ce388c5a6841502c20e1a66acca91b1e07dc2d08cd49afb4d249e481251afa0e7c0fa89c09afb07d46c7443f887e35f420a92172793576c1ce95c8a42f1bbc5ce8dd1aaae2d9a6bec43f12fe1b6436f86ef1afa05840af81c51c3234cc6e883571b6e52340ab838506024f7460d4dd18db21b7c3778dd1169a0e141808a69050236dc9ee82110482382c02f91f788e238026e8c6ef1ba22e726bec6d90dbe1bbc1c38d7d173a2d346e8c39914d135f636f86d9070e35f46e0cc0107222b5a6bec393073a2fb45ea812503ea27e2520ca411b820dbc6be4d7780b2133a6a3c0fd0db21bbc0e384152dca0c0ca5b80d70baa101221fc0fd02461b6436f86ef0dba10fc62492cf2206071c181806f0b86163433782070c5e57ec8fb85cb25bd170e36c86ef0dbe3124881806f259e170cae796d6887f105436f92cf087d28de193823c887f25fcb868a37087e386465c96d30cde19cc874845f183711dc705443f92fe28dc01d96252e1a105407e86db0db21b7460d816103ea07b433786732792184c19183270c7e15d4a74951523c613cc00e803309aa028c2268d471aee37443ba87eb285211dc22b843f1bfd35de6c084711afd306eb868c1a94830db41b58d76946f5c3420a8409146e05ac5208c1b8386306c90b93c980e219bc339845f21d1485e36d86d921cb18fc3374c1b8386105436f9515060209741de802f03ea063a520cd290db21cb436f86ef077e347452095152226349469083ad06ae545a520cd3905fa1b6c36c8d2306d629043b993c91a36156c2af8d351a5a18fc38f861f183529061b587d92252485c9e08d2526a2348251bd70d0db21b7469996d31972057c2b8856f09ea43a4339497f824615dc97790e512fe28dcae796fb029e2902b12c6ef2c4a589c5c75625ac4a1bbcb87cb4b0732299aa93c39f2a4d5bee09185772b9e5b5c0ff8cb92e162906377961f14825beab86c6df0056022400c808520c64e4c439570b8db21b742b7857109ea1b7c96783e52cfe035ab6bccb90dde3124103814f01ee05caae7c6d90dbe1bbc36e95fb03ea07cc624814f259e440cae78571061213d4b6b4a37a1ca4bbc37793492a0a28dc0fa90eb0b0e576a51bd34921ca28da4bfd0e50aee5b4c4bf8982aa0b1bbca828b82946f28dc2c38d8eae13471c18e57078b162b02b82c107027d5c0e6da86c71b555c06105826b04a143969778201040615dc36f86ef21ca31242e192cead9b32ec1158acaa1cb4bbc0fb82030dde363caab96cc8a6f14dc87256ff8dde3122977c57702464bbc0bb56fd976629d41148b02a43f017c90f844cad9f0b5c11e52ef82465b3c97753498dde2afc654839f17054bbe2bb81710dde4d24977857f2c3e053cb7dcfeb07220e4c56556cfad9e15dc09185370ea206ac52085f5221a366c70285370aee048c38c86ef0ea25be433981ab148217d488686c71b5e5bec6a449cd83322732520c6ef2c3e04942c2858914815bee0cc82e713995be637780510482084c11e87190ea242dc17156f78d8e19cab7ac6ef19562b041158b84ade712fc07a84eb0a3144be0fe85ee8c1744bc30556f187262e1ab77ce052ddb017c3cd56eb9b6211dc6da56e982be15c42bf56e784160bb412756e18e8201da9a4c6ef2b7e053c9a48ca8a67b13142244df39a5a11cc6984df18e9a024a6e8c1bd2cbd363e37796e09a8f363c6e88d471bf237cc6f881972679171e2e385eea6932c3c377839d0b122e0a2e1d6e30db21b7c36e96d32b9e440c2e285c306124d2420155638b12558ab72c6df018e418c1fe56e383de07542f750e58dde43945c356e1973a32a40928a38923332e4b6986d90dba246406b56df9976161467356dd8b12162c65556db80a61e6ab6cc71909de1b22b6bd2fd01ae073c0d24cc19976195c6664cb98db21b740e481c50add32d60fa81768c8b191432586551969191665c8645198105be36c86dd029a15bc0e4816e92fb048c37795fb12fa25e2b69c6d90dba01b40388570ad9f5b4429b96ceada35b3c2c496d10aee5b3c3778a75024a272c091858515c607dcb6956d18cbe5b42b6ac7190d915b4e0d5875102ed5b462bb96cf02461bbc2c48585092251f45d98ce71a0e049452381f7035617d43a8850d089234aab67d6cf0cbe199c65d56cf9586196c5654ca18dba59fa51bc6ef146e2e4c0928ca0ad9b1bbc6268b67024a283288ec0ed223928663398a18acaf))))) (q (q (q (ReplayFast.packedGroup 6 0x4944e681230e322a044e083dd07d206ac0d28a9315b2317c0bc90d10de636d43e687d10f96214c43782a90e2e1c8c3588ad4939b048c8f389cd136e2904541497d8cba23c41cf839d03e6048c20f9615154604945b481ab137523c60f988f112fa107c63291e72bc12da63778b69189125f632e835703e625f46548c75939a58924bec65d024a0d5c0f9897f024625f46e091e718ea0e445018a41181131d68f389cb15c629060d58c5f1b2e36dc6da85df1b721d445204c5f8dde5b3a4bec8f112fa19741ab81f312fe048c37789cd1b1e260c63281ab08360f9c079830301ae5b3c6db858f16f316f42f849cd86ca048c0a7816d01f25be485987511b2e36d46ba80531a8236bc25b813a91e319740f98123073623c44e68125139606ac56b8b69829e2d563a8816c939b1bbca5248f18cba0e3c20481f30dde3004adf91e70b42302232ec6ef0cba2e740f986ef23ce2ea437788ef8b422e3a32ec1f30cba23bc377841f1ba123be0f9865d083e1bbc4778b6b074229b2477c1f30cba196c20f81230e321bbc624814f02da5be43a886451b7606ac1738d55139a369232ec65d072e07cc20483a102461b6436f86ef14d23124ab48a6d2206053c180816d01f21d44859832d00a6111415b8d7f1b364a7c6a4465d83e625fc37788ef0be22d544788c5f16d62da45318c490cba2de4a5f4c6393c2169c4f14c5f8836048c3778c5f07ce07340d287511a7a547262fc6d90e5603e420d830318ea01ac62f8c6298eb01ac36f86dd25be42cc00e80192c9a117c06b4c638be21c643779529297e1b249874c5f96f24c2cb868b750dde1b742cb84a906d219ca5bcc6d90dbe1b7488192df0c5e19ba478c0f900d61bbc36e88f117062e545b3841b18be0c0c5348399169a4ea41f3950701ae214440c8597093e12a45bc8b99088e4eaa5aac1f311de17c4091817702da2d542c74c5f8dde2e5432e8a6896ab053c5aa86ef0cb6199c5364b558dde52a437786dd18be2d2c5148b5b0de6169c9d68b49258e2d5262fc3990be21bbcb1285a114d5279e69b94e91c3923be0f9812311de279c0bb8a418ab605b24f3c6df0dde279c20d92cf1891279e18180f913ce053c9c585cb24c1279e07c81230e321bbc0b8858d0ea242cc0d5805309a6279a4f2c36f216923be0f9897f02461bbc5b3841b13ca05c4477816c93cb0c0c37788f102461b7452081a513ca34f40799261179f13cc2ce4a41878e16b44bf86ef26460fa45cf8a4110c523be0ea8303078e1bbc47788f10b5a03e406b8a4110c62e7c2e4858e94831c6432086c914812e6e2f894ea96e3177c0da81e294bf347c2088d2683e72e6c0f9443fa36e20d214ac5a5196107ce0f98cd5087e1c6436881f312fe0a541ab8a5f1c4605acae44a5f8e321b4414a83570db21b746608a5f02d6057c70c8de70ae236dc35b80511a0e1e6ca8d4a5f86ae1c643688a5f091e36d4244848f08fa37fcb768e0894bf33046988d271a421adc683844508ea34acb768d2c852b1bbc52f41f3887e25fc38c86ef052a07cc5e78b6716d6196c5cd86d11c4638745b8858d0a062da2606cb650b422da25e7cbcf0d5e19cc5e783a103e61bbcaab897f0d5e1bbc9868e231c3a140c2c68a6a979f0e840f9843f0e321bbc5cd86d114e52e6e339843f10fb1c6436646458e32351a0f9c645073a0a5421f871903e61904368865b18e907ce1cf839d052a2a84322839d052a10fc38c96ff03e61b3463141f382460a541ce812510fa0e7c36c86df22064b3c18481f3179d21f6afd887c83e707cc4dd4b5188ee36c2322c39d07260a5436c86df0c8a317c5ec894918a2440c96781250612284433081f3179d19164bf86550d5e19143398e228c8b0d5c0b586732b910a565cd843f0832071c20486d90dbe1c6410181ff03ea0a54881814f07ca0fa4037970b02d6303432086d10c9e36b46be8b510c8a0494b594dad8e32190436883650dde00ac0448019010a0b8c121930d06ae589a606c6d90dbe440c0e3843f12fe1b745e7808700560064014802d011603248e494eb27c218bc6e68e2a979f1b6436f910300de071c21f897f0e32035c6f68dac852b07fc5cd843f083210244bf8719179e303414a8ded8d9a19cc6e6ce231bd638740b580ed1a6e0a1c91f91c7264930363208d7d16a20e4c6064d7d838e1b6c36c94391afa035c6c4c45f0c6935f636d86d9061218da606c64f0cb630325e7c6df0e320224042906305c621ca14acb9b087e10640e383c712fe1b7c377910f1afa2e0414a80870112031ca33429592fe10fc20c8d7d03fe071c20486db0e3236b4712816102d6035c9768b7506121a1c6ee8dcd1a72362470f8ded04de0dbc0738bcf052a30826d6c97f1c4a10fc38c816b1a721b347158e1f0cd2117c23b8e109afb07fc0e386d907c60fac6be8dad0baa035a6d6c6db0db21c6403780710d9a38ac31f86689afb1c649ca8872973710fc38c8b9b1a8f1b343394bada72221ca5cdcbad087e25fc38c86d11736388a5d6c2030b1d2e6e6be8a418dde2e5432a8b9a946f427ca56443f92fe10fc90b8a37175a0d5c989816106ca351c52091131aea0db46d65313a62625f44bf843f242e28dc5d683570db21b7c0b0816b2b92589cae783892bb5573e36d86d90dbe573c31a9376ac4f34846da8d75051a039c91f81072266) (ReplayFast.packedGroup 6 0x26521f8c6df05fa37bc6fa94690abe4b620c0c097008a4c3c36d8321064e1a5c15b8e051c3a34dcb7f84490f36016403184af0976007400c803700be35547158e170d0a20e417280db09c60ad40d6876f07e20bf46fb4045830212249878e1d1c5611c470784ed064e5bfca2084871c4601cc36c86df06422c2c9898387008a021416682d726b6491c6ed8dbb1b4a389c04082f7050213a442f4b0b89da157c0a58461005a20e2022c1810912355406d83270dde5bfc1b2930f1c3a11c470784ed288200fc03986d90dbe0ca4190869726260e1c58582e526924b94852804510712c2e16591ef1b76073414091551b29060636d86d90dbe0c9c34b81811a6e5bfcb7c8751012e18d41728e0f26f211b471181630711060637783271892121423786db0db21b7c34b81811a5a382cb7c875102c618d41c4937905c906061b2848511064c3c36d86ef06421a5c04b8d311a6620e427693a10296011485f858f08c21a142f281ef006600c400f9349056a060458581371a314e8669c86db059a0b5c69286871a4218249d08d2f0cee2ba43338d04a74312fcac65393a61e06b429e80590ea20b5c166832906420adc6e98daf1a56381404082850922381c70082f70abe15646ac8e032676597c2748d6510be059c6cd53498066007c9c94d7d8072036c0d680d3089210a43cd84af08c2017c02e88350a7a1d3cb2f87451abe0a1403b4d59818a1b6c36c8d851b0635fc857879b00b218dc00e805d04ba35f46ac533ba1961d1c2488097261e4d2499d82d700b236bc6bf8e01007a0a149d080770b1e038c0f78d9aa7430adc3b6874d27be1bbc193813927424f861b28c48a7bf38142248059095e20d46aa53a1a1961d1c3b988110fb21db43c58097261e0adc248934926760b3416b80591ba636bc700803d041a0a142ac80770462381c70180e30c8e43246cd81c71bdd4d26865874701b600e4b38533b8db61b6419483210d2e0adc6a48d4f1aa242bc3cd863700be4a741724045835a14f404b9313028201146aa84891a2d4c4e68d84891b0d0116022843d012e4c3c3778329064e0adc3b6874d26264cec2208443197658545c3533b812a20d406e8d311a3e07bc90e53138eda1d34062807106421a5c15b84af09a6025441a80dd1a3e4a8c0e192faa53b54541b2821926f206b40448d7d262614f42c6921d095e4cec3cd805d1a3234ec94e8d58a67735246958d7f253b20d494e8140a62713b436d86ef28d242fc2c784611aca1a142f28031003e0ad40c081369afb0d946be94690b1e35246bf81ef267535f636c86df161635f41c34097a61e1b6c36c832906421a5c15b96f90ea242cc02782e50032007c0299313012e37fc6a48d65107249ac852814d0c6e5b446bf95151c020d940b5933ba53e366a04bc2b706424c3c19490b3009e1a5c3a896f905ca006400f9313090a025c3644d5b82c61d9e1c48c48812f42cc00f8019009e1d4436d86d9107249ac85281ad029a18dca8a8365012e35446b58cb91b0a4a7c6d04097a166007c852853d006e006c02787512df21b6436f816b0b1a0e1c0d5921d26be12bc04b8d5f1a7635746ad82830c1206544e240978dde34f43b3874f012e3504141835713691d9e3b3915b2cbe35d40238d70a6271d4436d86d91c3a35546b6883924d642940a686370a7a361ca8a897f06ca388c94f816b1b494c3e34b84f70d91016602c879aa61b112402f8946a5df13dc2698d491bf6563441a84b31bf946de17b933aa12b062ca424fd1a12a3f441468e44a12b0a041418e569cc30f0c0e683bc9ba307bc2f749958c8e2bba4c7c5a10b4a26fa4c0c8f501ad25b608e818e92cb39844b691b712ca39844b691b71c8d25b6730827f050a09b4726496584e639124acc47708d639ba4a3c44d0856133a480c033089923b62d485ab1911228e1ce88a29107220c4b6888990fe04c4afd4883810e220c0428019005225940d38136910725940148019026e22240fb81f5120237444a385a1110522264c081f703ea222447689591ba126064b28029003204da4b2c96d2bf621fa4acc959128f0e744a349598b4616844ac496192c215f42c3898092c325842c0896492db374432d866113292226043808b0b3a14946e88085005a19049cf8695099e429484a864f12da16844c74883873a24f243fc87f0b5216ac2d28959273e259243fc8830b4e168443f939f111124066e8866112014b9600c802b04811e76076879c91eb0324b3e48ed91ea168447652578b4e25e2010c02d00320082498c6931261485e045808927bd3e0637286e90c691e9616082932c0e1e9277dc64108fa510a77cd3a11df13ae675c8f81032e3bea8dbc27905160a147e35103818e031443983fca1a33a443048e9a9bdb02ec92b4dd19336197c4664dcd8112021c9724dc1805a00642274dad806214ac6c7c59d2bde165a505cc4f0b4a282a6a3d5972755335632d93ac8cab1a7c32a86f30e2e4d1449588569467539c5194cb18b4a16845154c7589a6133c21e84951dbd317e24f85bd0b2d2a4e34c831f123e143c24f84ce94830a9ca1a82e5139b03cc052497da18a4b8402d96c891e31604977465d83e619741ab897d11e231d49a449c18c7e42fc34248f192fa1974478839f07260d5c0f9897f024a27349e481f308360f1c4bf865d06ae23c41c9839f12fa)) (q (ReplayFast.packedGroup 6 0x11c3b4878c96a3081c28585ed09ea2d44246847b1c112d4660d8e188a931bbc6248995010a01cc36c86df0dba05cc1c38389038e478c5a8902f040e165c2548c5f094e15225a8c1c70db206740fb924b0baa163a4cac1a11bf108be11784f9059a02140a286d90dbe1bbc1948321064e312402286c70bea17c44ca8df902ba067c1c3838903aa492c2e491e2932b08bc19380450d8e17c43778c49132a01cc0b68d6900da052c23b816f09ea359a4cac22f09f20b343a580730db61bbc34b812302ee16341408357008a29b453a8a6714d2190437b8687275a29c2117c4f900e605143778327045e37e40bb8b690b1d08be19386ef18920d943a5828109f20b3401e8073056e0644050899513f605b40cf8b51041a08bc6c58d7322aa039c6c1422f850200f4a3187430f1608bc6bc8d71035e355a6bcc1b11aaf462c6a1c39d2c652d466c68d791b32038c8aa49fb829e163a4cac191064e1bbc875874b0502312427c82cd010a00f403986df0642559c0ba83c300da052c0a7816f012e36844ca92691c3237d48ba9270932b1b745e78da2812f025c9e49504906b13a440a478f93f629b227ec54312fd13e63a5803d056e0114363866f0c2613e46a78e1f01b61e3c6e3862f1c1211c46ff8449095e20d43a7874509f91e3e06d878e89f30114337874b01ce11dc4ca84f9007a13f6140807689f311dc2468483056e1d043a1880b0e9a20d425784fd09f212cc2248dfd1c0237ec27890bf00e25b0c0b7853d1c0606b42d949958c26355c6a5862f1a861e3e13591cb0f1e4f923a5c69716a21d2c4ca84f7008a120c6e2866e932b2d443a582cb0d2e26543a582cb16a21a5c35780450cde1b1c30996ab1b8a353c6eb84d31c3e11c417b8d7d1c111526256963101a60da42a4474b96a2350406d807d0d2e0b940318329061a0adc022866f0d8e5c0c6de848308ee13746d78db1287a112431784af099e369c41a84f105f61d2c8f781ad10292d4616b8ddd16a2120c02c8dae9bf3015409b4b519bba0b5c5a84ddd85ae0c34b8180449b8b1b6c15b82cb261a1a1c6ff84d31ba6381c23b82f71bf64bbc317958d0e96370c6fe9191041e586a6cfc05d026d35f6ac68e13084a12d4b05416f8dde0ca434b91eb23de021497282e4828b35f4190802f0db21b7c0a2810f064e1bbc624838904be0d94088816f291a00c400d86971ab21e24b75803d050211346cf84832691367e6c891551afd35f636c86df028a043c19386ef18920e1c094816f0062006c011802906521a5c07380e301b635f46c1cd591b3d35f69ad81c702ce081c28585ed1a9e113427984cb01491f7e29e85d90b1d125e105926e828b05bc03986df0dba125c0a28121038605b23c4c62f0d91125e37783271afa1bbca46816f261e0c84011802923d64cec018801b092e36d422684831b5d125e36f86dd02420c9c08286ef291a05bc9878321004600a48f5933b0f1200c400d86971b061134364866f1c36125c3a091cb090611dc6e1862f1bf5125e33786130fbe37746fc84f10c5e371424b8dc29bf311dca134ddda2861dac13592812e024f948b683651bf24c746ee4e1b890635fa6c1c16f064e0414377948d261e0c84011802923d64cec3c480310036360c9c9874100c611346ff84891c3a19bc70f84711c1213c427a862f1c26386c6e381bf05f64d9a9c9c16f0062006c8e580451b8e1134337862f1bfe4d262388e088f131bbc15b80ab01ce038c06d8d691b3e353c0b082cd1b06375c6248365225a1dac6da82810f114cee01180290db21b7441c91750a1654ac2c7530f82de01cc193930ea627142c2bf530f8dde35f40b9529d8bc643aa0b7c01b065242cc0b740978dde4a7404b85790b022e3a04bd29d0dde025cb7a529da53a5bd42be8ce704562b8a94ec5790b025b323b3c6d90dbe1bbc3b34df78dde38646d190ea9b2b1b6436f83889afb051c624416f82de34c46acc6c700892c2e9ad838682df0c9c00d96ff028e00c436c86df261e11343378d2b08d634b43178388812f15f45d4404586524c3c022809702de38746ff8e0908fa4a0c698416f864e011404b96ff0db61b6436f86970c6a05bc7028dfb08f211f47008d2b0ea2058c1f8838882df025c19396ff06520c849ff8449221a1424286816e932b0b949a4952287e34de49bb82e482df06041f8816f28310fc669b8e0f08f6388a0c0c6df0dba163ca759121248e4b3a0b7c6d90dbe1b74441849108fa035c705814b29d6491c1c340978dde0c9c0aa80971891055634b86c8812f06044418097008a1b6c19086971072055416682d700b24e4c3438dd31b5e34ac70390bf050a37f433b8ae90cb62bd20aac3210302220c41c8097008a1b6c36c83290d2e0adc0aa8d2b0f3642bca34814f00be017431b82e5253a05ba0aac3210302220c41c84ed06ca01140aa9469217e11846a48dfd132a0fc49a44155830212440d68365012e0114987832906420adc29e81551ab24cec0a04995830212441908883107213b404b8045261e0ca415b9261039a356499d8d7d228e36421f8c2cb0302124419088831072025c02286db0db20ca434b82b707e2381c71290af28d218dc0aa929c87e31b64396803901b601f40318883107206b41b284e307e21dbc05c8761095e1f5c3ed8449243a38046d78def0bca0a1470190c90e3e) (q (ReplayFast.packedGroup 6 0x1fc0058e951d1a47ec12783b9060e0adc3cc82b10fb619d435348f185da019c858875f22fe08241078811056e3a54353931b21c219d41da95a687e310c427880710d661864139888305da34ec99c8e95041e45b48fd87950f320ae486587db1d221a9c33a958d09763a6c2448e2d214a0fc4867853d0a4a3a2c490836f020a04fa3b3c1c103721d9c75248e18ace42fa406d1cf1d1520268ef8e8a8f1306bc3b3c5931d191d8e69d871a8e971c742eb456582f2159471681631d4611cc2368ea10b87443474d456580e611ec23884771d463a6c750816124fa006c018811b2a72112a29bc42d006913f685b84f984d23a4214cc20f05323a7413793e28533083c17d91691d22099c15c824f0c264bc474f8677053245e43d8815f228a3a3a200c2fd09ba1184231853d0ace157c3098ea51d461c7c0e086ab26c6203c41943f19d524294853853d0ace157c3098ea51d4613a41f88e9905fa1c7c0e086ab1066203c2db85dd02be3a3a1f8cea9214a159c75284e90abe3a8c85386130a7a13b407d806d03a24ce474a82f707e218bc9098e931d22083c0af8e8f036a17742d98269283a20321f8cea903a203ec276806d26723a5417b90a50ace3a94274855f1d46429c3098ea71106035c18483031d26583474b820f0bfe09cc12787990fb61a9c33b8e9f2b1a12ec2428e9a8653187c21184e708ad0c8604c81aa841b0834736847720b9083623584711cf907ce56683cb1521065660a8c79079230e20c0c18117b20f4c6154181879a0f2c5e4417b8aba155c376416f8ac2159459c4145a932310204bcdb51b5e12dc6a0404d81c60772023cc59142a04945b94045814a0b7a021c327041a011cb7f80431a3e1b6436f804d1a66025c1c4962d00da07140b79313008a1b6c36c866f0afe100431f4097808e08340268d330086347c19396ff0db21b7c194832100de025c3638d371106246498992011615025e0268043041a011c68f8327028a0ca41908697012e1e240bd40979a661bbc36e83f126ee02144ca8d2102e6170c04b92ab240105ee023820d009a37cc699404d808e083419380431a3e5bfc36c86df0d2e059c0b08d1907120e1c03781c702de05ec32e8181009a34b20c0c7890cde1b22026c53d009a346a0bdc6d90dbe05841c4806f0bd613b40c0404d8a96163c2f38d34808f1bbc1938c49009a010c3778327008e05ec0af874b1aba1d9c6d0417b808e05ec026806b0db61b6436f83290d2e05c41c4838711e2071c0b7875125064cac31a86c709a6065427c835703e635fc29b8d8489f335a45cd8d6683e707cc1ab84f91c02382c2358e1889f3150c29b8dfa832b36dc6ba8db109fa357a023c365009a010c0a286d90dbe1a5c0b581631ae60e241c388f10ea2365c6ae82e503564d7c6c58d3d228e1d8c023417b8db21b7c34b875102f6058c1c483f11ab21e220bdc365008605ec0af874b16d236820bdc329064e42cc00f8751009a1b6436f869702e20e242e183f1214a1e22026c329260d010e377832727c20764470804d02da083402688e11a36356469884f9028a0c8434b80430f120fc412f8bcf0066135423140438db21b7c4708327041a0134b7f83871a36356469884f9028a1a5c69684d9179e0fc412c804300b64a5a021c4f9064e083402696ff0d2e0fc468b8d591a6203ac4708d1b101201bc0ec8321056e3484172804316a207540b784f32d6a34bca6984b30772025468e819502f52f3e0d880eb0dde0b346fc819f1a4a3474040810b0e720bdc69c404d901205a419386ef189213e4478880911c2356403781d9028a1b6436f86dd06520c8434b838721660074026825f0f120b940d5935f16a207545e7816e973711ac6b24b518dba2e6a478c0510ed123866ac880909f208341908327056e058c09c85772dfe05741bd8d191a52103432e81b311c234848d687691a2e00dca2348e19a521b64377835716ca2dcc53185230dee0a0c69c872d15fa1c7c4708fca90db1034554480989f20764194880911e221b43a58b690d8e01bc0a286db06420c9cb7f8e230296220c0b7883928ba4caa478c1d90bea13e403788f116a22da67f5814f0afd2d460ec85f510120c9cb7f8e191bee052c0b784f51c164a142358e0091e3202419481d910db4c1c0b8480983b220240ba4859a14a007ca2247698dde084412044f983b213e4193820d1a461da46e486d90dbe1bbc624838902b61d2c6b087678ece43aa3b4c6d90dbe1bbc6ad44f983b21b6c36c832709f201b43b496ff0296053c0b788090b1e142c2f896d909ea4392404c06d064e0834b7f814b02de053c0ec86ef1a661d2c989929d1a611da627c806d03b21bbc193815b02c61d2c3b48d6b189243ac0a5814f0bc605bc9898d688ed3076427c8697064e058c3a5806d02721b6436f86ef189243ac0a5838502de0f1c3b387691ab219723b4c6d90dde1da4ab486f70a4621b457e872b0b5a5b642a78641101221623b4c6db0db21bbc3b4886d15fa1cac71284ef09e613d494284cb1c16552c700861f28ee340a3b4c6ef2a6d1d9e377897f11e215e4a9b474b80da17d42f7850b03a605ba2a4c01f08c513e61938766845f1724395420d8dde051427c822f132a0b34042874b06520c8419382b718920a042a48161240207140a78b51032206740fb80971bb235ac6c9820d2256) (ReplayFast.packedGroup 6 0x3a6c0af801f1d1606f4754847f1d4246dc85245cda7823a42118c5cd04614c369788e9ea447122423184291d35356e6ad8e9c846301ac07b92ed1d2a0bcc8b48e9104164a0c859815f1d36006401b8e8b26b60dbc1348e9705be093415c87910f1608c48f5c44514a517362e68e930c5e4caa2e6c4f109da3a8427a84d51d52173474b928523d5173617d80f722d23a7c0418ea51d4209bc0768e910416091c0af85cd1d16093489493cc96a3186475445cd9d260dbc5a844019d521ad426e80ed0c260ba406a853d08023a2c03281bd19663a4c1828e9526e2204435386ab0cee1c7c74f85cd1d4932ce0de806506e6002c8b79189231a003c12a400b8012002c9fd440188ba1002657c081041e506c9118e9104e245a471645cd88ba0a3c2c28ea90a7a184c04082e90182159c2dd85931d163a3403281b70b9a3a5c65795952c623a8433a86b501da4e8a657c6130b263a342e68e9705d234ec65784bd1d411736174830106063a4c74c820f06e61732657c0ed17d1173612a8771279d161675480d50182137427384e91d423a7475285591d461614b5585bb0a3916162dd85cd19661a946578cf50b0a3322977c48d1c594aae35786b50a3a3a8294ec1b103664a06745837b1d31492e1bd8157023257128fdc0d901f238b407e8e8f23f63a4c06092711d3a492c12f527181f238b4080926988ee3a82925c0330186118a0b7cd3b09ae136426d8e9f1d3a3a940b794daa3f706c417991849b0714f42a58d82a3e3137475047578b2201c40ea84f52672036469d87571d2e03e471691f1230a3a4a8f8d51526f21c3c1ba86310dd91d5e58591f10772164427a81d52672036418380651a76020c26b87610ff21d5c75192190ab23a6c9a38461084a1264019867505691d5e06c806509ae020c05c8785077202242f1875703c60644204935f29a24c7400d80310bfe55528f8c06525e258ec9908e9f00623a8c9af81910ead47ae0b58e9b23bf11fc75151b78a7a0bec8db921329123a428dbc79521960dbc0a044f980a213e28d6c62f2656118a8c8c0bb2165455603580f901ad44fe23b847b1d421794751512b85fa3aa2872c3ab218306440c74f039d4a439429f8ea302c23a3c8a18df700c6036423b84551d42040474b828708223c0c74c841711564302872cea51bee018c06c912b08ee3a8499f81011d1e439474b81b51d3e020c9b390c105da371474c512b9d4a202c2ec82011d1e06d42d950e58fde202c6fb80c308e211dc74d8ea10856040425d85151d2e12b43578ea90cea16e41788e990d4e0dec30f8e92a1c3040475090d389063a6a781c36506f63a4c7818252a18306cc1778814a14f3a5c14381d900e6040c0bb80d90182518cb308037000a3a4429b92231d2608449b4825c85eb020417a916e9bef37dc6fccdfd1d4137de6fc8e2d015a02dc26a814f1bee40be1b28d3b246e5a842308e9b0c261c3c219803f06f23a4c13a913e9bf3058c6fc4e1b85da0bcc74b91f11d2937e60af8e1b1bf23a8270dc14f09b2135c74e90bf1d3d384e99f8dfd89ba3aa26fcc177029e5a746fbcd671d3937ce21890a49bbb10b4999450380de34ecb3080771d2200dc108803f006a10b474d431b80d2135c04180eb08d611cc74d8ea300a64a1474b8d731b8e20543bf87af1b46140c208831d063609bc13d82b71d2647fc7484dc78362058c7454dc586f63a4a6cccd991d4936f630f8ea89b4710440f14d998a9614fc7458d8d82c63a8a6c5c1611d45360e0ab8e8a9afb08447488d75264d35e674a8e911d2e0b7c15c8d7c9aeb34ec00e8033043a086c6ba8219044a030c07b80fb01f23a5c16f8d789afb09fc52b4d7984323a5415c8ea31d423a3c2f180331a761184231816f0c5e17cc753827f14a935d60bd8461018642ca5e4c4e517923a926b9c2f11d5135c63d18ea09acf139c7544d6188da170a6aec00f0499356e0b58ea301ee4a0c2368e9a8f630eac20347a388ee11cc716816b1d450f3e33b82eb01024cb415c87a322f21f6c3d88759236e0f3c18d4d59a7ce42ca6abc46f1d3534f6a9290b29a53058c7164d1da6f2545403782ff06f634a468e8e8a9a531dd4409951506f63a2c1828d3b017e06b40e381d5066a3a3c7528ea909d21b1475085df0b6614f42a590bf1d393476340870f06ca347419682a71a520734697d1471d1934a68f792c12d6a1caa68ec365082a3a3c2ca81b1266a44b263cc42525063a6a0eec7291d2a02240ee8e2d0812104474b830301f231e4746807f10ca42c41b7820b1d163a4493082cb2cc931e607c83030e523a540358087039a035c1dc931d2ada0d94385886501063a7c279872a8e530204a1241dd80ce31e40ee8c41010201fc20483651d2a4c74746453780be34ec0d681b5036606c40d78ea51d323a2c74684ef0bca156c0368087022e175c99187290b220ddc860853683bb2fcc3c2918503ba3a2c0c88c4106d63a6463c808100fe3a54746811726bd31e640a90b10e820014a314c4184a621948a180012dc130e613382711d2238b4615cc1b24263a8260dc26f08ee38b417d861f08e645a475180f702c63a3c745841106de4c948698252979f12ecaf6499581d206d44ca4bc989be136474f8ea10116201a5cdc4bb1d352da634a86ca96a3057c7454b0b8b263a7a4cac6b30c3209cc17688f10102)))) (q (q (ReplayFast.packedGroup 6 0x456474c483580223a4c0d6925a82a3004474981511d3207440e68e8b1d1a20d48659226906b34bc75381511d32075475281cd038e3a3c07189b91d1a01fc0088e9300ce06b43a391cb1d2202e40088e9301a20bcc17691c082a334bc75380111d2606b406980bf05f2054474581cb03a607147468ea51d1e01fc07188351d2e1b1c206926f0efe078c2ec851ca4df00447498067035a26e440a483582a23a2c0e28e8f01c6072c746807f03a63a940088e93035a034c05f8271081e49bc0f185d90a3a004474982f900ce06b435788551d5220d43d7526f82a23a2c0e28e8f01c6072c746807f03a63a940088e9305f2019c0d6877f0f0a20545f984e50c264ccc74e415180223a4c1b982f9035a49bc0a88e8f01c64612937c0111d261dcc894827500223a4c1b98d2f1d4e06b4068863d28e647cc0728e9123833a5474b82cb238134be0088e9304f24e840718e8f038a070c0e38e8b1d1a3a641b9815124de1dcc865800522521d1c69786132d4d4f3e23e8e9ca743509c74f808300223a4c13c93cf035a4e847545427a84e50e62448e9aa86b4dcc15a5427897611229e7c0111d2609e475480ad016e004474981ad09d23a940e981d510123a629e6c2b5075605fa999c4e126194ca606980bf0a394c9e07480e525173a3c1188e2ca28b074c0e78e8b266a4a2a864c2eb057245126f6c2f1279d35e607296609a5f01dc073848908fa3a842e1ce9b215e3a720a8c1c5038634bc745410b81ca102c177968f07aa0adc15c8e950756428203ac4671d39004608580111c5a052c03a401182a2042c0e28e8f01c6018c0e98ea503a23a6400881ad00ee1d142e195151d2a0bd44dcc4e91d51170e0a5810a82a3042c06880cb018a34ec01e803f1d223a6c108825f04ba1c3c1bc81511bb9042e08585c31af226e474e4d799d4e01d41b282311d1e3aa47458011035a35f49a38e9701d20bc43598d790822050418e873b0ee526e62e1807506ca08c47478ea91d1606b427389b9268e3a5c07482f11af24f824dcc0bf264d170e03a8ea91d16170c0688d7d03df18bc12f410b9d1638b408593cd1d15042e74781c71d32072475281c31d1a03440f7825f04ba184c1b28ea9228e13a417e877302161f6440880e5219107be74781c71d32070c746801101a6034406580c50436086474a83c5075a07bc97e8a950b4a26e26bcc1d9027205c429e80bf1a3a3a742a58ea503aa3a642f0c5e11af1347606980bf28a242ca03ac0bf01a23562008c0bf01a201d474580111a3a098c43b8e9102c63a8c1418ea7250618bcb4c4d1d80ea052c74540759a3a01d40084d1d81a2097400e80bf2166004203ac0751a3a18bc75485c39d3a139c05f92831d360d942358ea124263a446f685c31d31347612c81391d4e4d1c14bc2891d2d01d605f80d1265100460688e2d00224dbc9994011a84e3a9c7168063035a02fc06886130c5e18b47548e9d09ce004474581d10396074c0e28e991d1a3a9474782fd0e3e01fc07184710eb21d7c74d917910221aac357807504ba54541048e95052e0adc18883311d2d01d606580c51a760964140837902a237747484011a84e3a9c754862f1d3a139c314862d1c5a01d40088ea50392509203ace2d01a20974108933280233a742a58ea90c2606b406980bf1a760d940a087750fd611dc42184571d423a7c03a84710842003400887391d360bf417882f709763a6474b8e95095a0f9c68e96c6a84f0a347165425a79a3a3a3f3c80f0fcd507627384e909c63a7475296c31d3d43268648e96a8331d043b5928aa7f70db474c53e780fe1ce29f0cc0f22ba02040068e9508ae184c9bc53df85960cc29e7c6b306394f360ec93ad827205b2085c10b00fe06b41b68738a74748dc74d53a180c60bec30c90b1a16248ce40a80052dc10fc6038888301ae4ce4174830906063a547498e97041e2d4412780e50f321f6c24792331d4219dc1f88e9ea72742cc716534983a2055a9a3c0f90602097c8598ea700a63a6c00f86131d1608c4747929d0602220c1b28d3b02e212042378ea11d3a20e485286311d5214f42ac817b02823a941ba87731d321f6440890c8a67711ac74e533385023a42987c0fd24012dc60738b70a3fb11d475341dd9b7a082c1188e8f01d606c4128879523fa0774866c2fb1d5137b618480fb04623a3c0d88ded221a42cc4038e9b003a3a94211825f0a96184c8664bc98bc23a641188e8f036209a413d8ded1d263a5c942830901f234f48598e9b17920d9400e842304be184c8958ea1100e3a942a590cda19a0502895d28514c711ac74d45e194c63a841188e8f03621364075836d081a47f4895915b0f061782895c2311d1e06c4034912d001244ac05c51fd84623a3c07581b10f0a17862f081e2a2b30db4105826905f209346b3c795231a432c8b78a7b801244b2531c36d04623a3c20681b10b863a4c105826905f2093493787951d1a432c3eb814107b214f42a5871d1d4a073c2f2966e8b87170c07d836d04623a3c20683c7044a06c453d92d7261e47f474b841705de3a5c13d8a63115601a4553822d1ace456253dc2311a7a3a5c20b827b14f54c3e2378ea6a1a30db47454d79a2d23a426add0d11af108c61188ea702d63a8c2458ea1090a170a118cd5b01ee08c4749969b235908c61188e9901ee05ac94190b31d46) (ReplayFast.packedGroup 6 0x123c7504d1d8ec60bdc74a868305fa3a644f28d3b069a0df429686ec99c3008c01480fb23f12dc6017825c94f7113c74d476393ca3aa417b8e9505e23a5c86f82cf0ec527968668e9290db21b469d821b043a05ec7518033003a118c061848d272521b6019846490930d2caae95d2906b01940338dc51d151d5e26e84e709c63a8474e8e9f011620e230ac5a503c516ce69d84831d3610b423b848f091a3a747538ea328ae18bc0bd84648ac3019c073827506d647cc8c682f5036606f427dce8f1d16058427cc48d1d451036749820b1d3a4f8c3cc918d22521fac2068d991d263a7410593e30f2a432c8c684e705f6019c1188e8f01d23a8407384f91d46058c6e38e8b22de0dbc53d44f988e63a72206c4e705f6187c03382311d1e0ca422b8e9b001a014c2068ea501d23a8407384730ebe371c751440d84623a3c0da916f01b242ca1d4c40901ce105474781b522722dc2128c2f72c35054613d8e9081d301ec74e82311d1e13bc07d81511d46371c2f2851d0752484c3638e911d2e09ec1188e8f0d8e3a5c0748ea905e2139c9098e910d5e03ec034806b0022094474987371d2a020415c917e84a31b1c74b8ea905e2484c74880fb04a10ea627780fb02a23a8c2f2851d00f63a741188e8f00d60044753888301ae3aa430b83a91d2e478c92383231d2618e474c827710d90ea627780fb02a23a8c2f2851d0c2a1a5418686ca82a344340a8425184623a3c208820b01d201ac00893e30f2a46343c287b321920c7474a92ab2672176474c81b303c50546b4c807b84620544214843107523a9c03d8251081a05c203dc01f00f63a5c2188e9f010610a474d8ea109ae477c6b982311d1e03a49908dc70c5e3aa474986b500ce2054208826f230d0ea60a884291d360ea42408ea087530ea4745840d8ace5a721d4c151085210c41d482518bca185467090aa82a313d4b1d84610ab23a8c0a88e930c5e3a9c24582511d4109b600882e905e21032128cea7110601ac00880fb221a45a439b91e31ab5054627a84610ace3a2c2b0853d2c76184c1188e8f00d6004469d81511d42094407384fb1d4e189c4308ea905f62fa4659826d1d1a3a6427c8087076e42ccaaa80c127ad13ee12881511d4213d41188e8f0022220c0e1826d05d20bb4206d1551d2d09b6b1d861309ea118429e85671d1606c40e58e9901ce1ca45f48e950eae3a32128c1511bf1072e1b994752d4d070e13682731d2242dc74b415189ea11842b38ea901d708c47478e8b036246da008c1ad00223a4c0a88ea101ce212471682311d1e03ac75281d303aa073c7458e991d1a4cd417c837300fe1ce427d840c81d7054475088491c5a08c474785df09b6039c0088e9300ce06b40758e8b03a2072c74c8e8d05f201fc05c8785106903ae0a88ea109b6212471682311d1e039c0e18e9d00223a4c0698251039a3a6417c837301d6184c23392f10a7a3a7c041915c84a3004474988491c5a27941768e97216e3a441058e8d02a23a841188e8f0bbe136c0e18e9d035a034c1b7922704d21dcc3ba91291026094430984670a7a16ca4f2ce8d00fe4cd40a88ea109b6039c0088e93035a0dbc39c484982a23a8407381c31d3a004474980d3091a120c7518e9b215a48dc90c86130a7a157c7528ea91d1626e417d8cb317d23a640e68e8c881b103485a4835881a078a075c0111d26054475080e705f2070c74e8cb30a7a3472073c0e701d64a2a2f0c21305960aba0e1c1511d42070c2e6c4771c59070e0e18e8b02c6054475081dd88e63a8a0e1c1511d4213640088e93035a070c74780eb03ba152c75281d5039e3a64746933505f20dcc9f341dd82a23a840e18e8f01d613642e68e99039a3a345f480111d260bb474b85cd1d32054475084d908ee38b40088e93216e3a44134836f03b917360a88ea108ee38b42e68ea3017e17820e1c1511d4213640088e930462070c0e481c71c5a3a347528e9901ce152c42445cd82a20f662398ea082a3004474985cd1d4e09dc0a843a9846204e40b8415187b20ea474b81511c5a004474990b71d222ffc1058e9903a23a2c1b790cd04991ed62c6851c87b3054471682311d1e004474981ad0f2a432c3eb87b51d1620d4913836f1d4a3a340e68e9905f210341ec871f1d511ed60e88e9913ca1ed475149e582a234a23dac7950f8a173475381511c5a08c474780111d260dac20691348753054471682311d1e03a42e68ea700223a4c13981ad01a602fc697851d0bb21ed46ae89e51d32103c0f187830f860dacb54864b075127962ec82311d1e03a40088e9303a207347459335082227926aec2311d1e03a40d687950f0a368a697c6af0f6b004474981511c5a1734753827304623a3c07480111d260bb40d68411063a1ecc3da915b231a1e140f188351d4a177475181631d160dbc6ae912c906b07548a28e988b9b054471682311d1e00447498d3b106a3a5c17680e90b9920d605f80d10d8e0cc484d964e8b9b004474991591d4a26e4697807f00123a340e581cd1d163a6441a83730b9945668ac81d31d1545660e78e8d03aa3a640088e9306e646d42e6c77100223a4c0a88e2d24261732697c1511c5a484c74880111d26019c0d680b90ebe432c89491591a5e3a2a8acc0111d26074474c836b278134be0a88e2d24263a440088e9300ce06b441a9335039a)) (q (ReplayFast.packedGroup 6 0x13d49b88ea503723aa20bfc1491d1a047c08e80131d1606f4032802f1a7627940bf80d509aa13d413293711d4a3aa41b281b98fb247620bfcd3b02923a3408e811f13ca48220bec1491d1a047c08e80311a7613c40be8e9313ca118a0bec4f102923a340098e8b037a02040328763020a00c4107837302a61e7c3ea916f23660f541ed830f0b2647cc75287950b62432c9de4153a2b646340a191d71f0905260098e8b037a04140bf80131d1606f4147808100ca1d8c018877b0efa456c05c84d50292118c26a80310b0a11820a4c4d500263a2c0828031004600a400880d71d521374750933f19c23a3c23088371c59004e0098ea8823705243c840138026046c74b830305fe0c0474c8e951d26054c3c8817d0c260dac7c2417d82a61e44009811b1d2e0c0474983031d320bfc74a817d1d3a0dac422417d802603549044153822e3a34009811b1d2e0c0c74c82ff1d2a0eb40dc810502931de40bf411b8026035408d8119006200bc69d81491d2605f474e89e508d2054c130417d820a045c746801302923a4c1848e99060a3a541d681b9264e01fc3b1817d1c5a018c2738d1c82fb004c060801b2165052600980c100360524138939282934c9c0dc801301aa045c746807f0ec600c40be8ea509d2052471681db1d3a48f499387291d2a0c1ca328e9883b74c9c30f941b18563a420a4c1b900ce045c746807f0ec61d7c89481491d3a48cc9f14149802603540a441bb89223a8a0a4c031029211820bec03102fa13742738ea10b6a3a720bec067264e06e400981171d1a01fc08d81190ec600c43af912902fa3a640dc81171d1a01fc00980d50062488474e861f28c905f606a80c1060e3a54107829927c638b40be8e9c8373004c06a80c1022e3a3408d81190062008c01480b5037606bc0dc8ea51d1e3a64118935b06123aa47168e971d2609c40be8e9d08f6362a0bec0111a760fc42b38ea7218e11a2009c1171d1a00c40ed82731d3a004c0dd92211d49004e01480230022076c06b849d1d1e4cfc754930f1d2e1ad426e817d01b2004c74c8b711d26045c746807f0aca23c224ecea91a5e12722dac5672149127608b8e8d035e1594754817d0052008c00881db01ae03645b88e9300ce01fc3b18105005e02e43af877d1022127439486ad1d2a19d49e6456584e63a740ed80312479127608b8e8d035e076c1398e9d00621c7491e8b711d26019c08b8e8d00fe1d8c01480230022076c06b80d901721df40be80131d3204144328365093909ce754817d0052008c00881db01ae03645b88e93022e3a3408d87630c3e139c1e28e8f035e09cc2cc449d8f6205fa1e2c7a3267d09ce03f886506ca15920bec02903b62dc4749811b023200c469d817d1d4e09cc4308e9c84e700a400881db16e23a4c7548c391d2e455427e41db96e23a4c13981db1d3a0f1475441db84e62dc4749849d03b63a5426a80c300ce045c746807f0ec613d42788ea51d3e3aa40dd87610ff2213463c84fd84ea38b2139c117023609cc74e84f509e2167a139c273093a076c74a84d516e23a4c08b8e8d0ec613b42778e9d1d523a9430f81bb0e51127608b811b01ce3a8427784eb0b3d0f1661c8e9704ea13f471641db822e3a340ed81bb035e3a9474784f509de35c474e41db83b613c42758e9d04e73a8423b84731b1a38b20edc1171d1a01fc3b184d516e23a4c03380b90efa041401781db056a0eaca578ea509ea3a740a3856483b73a7c26a807f0ec6019c3b087f90cea1354018801b093a126c21284af14f505f6008827304f23a5c8aa8e2c8027045c74681b9078e2dc474981190ec604140118029005e0044754801301b2039c06b8ea109da13bc2758e9d1d4a3a7c30f871f078a14fc751817d10661fd4a0b884b0cea2f2c74a417d81ce3a842778ea5015a1df4407817d0b6a076c0b08e8e878b4dac3f385b880273aa408b8e8d03722dc4749806700fe1d8c6ad8d5d0ebe02e48b79129101e1f941e2853d1b323a7430f845700261d726ccc53d022e3a340dc80310ace157c7528ea30e3e4d8c9358ea0878b045c746807f0ec606e45b88e9300ce35743af8811225200c46cc8ea5078a187c2328e9c878b1c7c1e38b711d26046408b8763005e505c33a8bcb1d2a3e141b283c49b332dc47498067022e3a3403f8763037235743af91290062498c74e861f06d651949e08c3904ea3a4474b90b71c59357608c811709d2139c2718ea51d3a3a7c86b94da9ab73aa45b88e9300ce045c01886131ab61b8438687070e1e0f146ae84dd09ce3a848528e9c9abb19d43098ea91d1a06e41e3807f0ec600c400d8023005e1d7c05c88110efa1e14356871f1d4a357427996b50d1a1a4cb0082ac9abb06e408280230052004406b85d70bb208040bf8e8f0796078a1e2c1171d1a0f1c5b88e9302321d8c0178bcb1d2a0dac1e24d5b9d52045c74681b9078e2dc4749806700fe046c08c8763020a00bc69d86ed0bfe2f2c74a83ad1a5e347668e80b89a5f046408b803109d213742738ea51d423a7486b90a49a3b1df40bf4bcb877e0ad21e2c1b9078e019c03f828f075a3e141e28bcb0f2a46343eb916f0d4a3c925b8c14716e1279631886330dd91d8e754876313ca0ba401782fd05ee0bc474c8e951d2e347412e825f252a1a3c34996af07ba0ab268ec9e505d200bc68e825c9a53) (q (ReplayFast.packedGroup 6 0x3ac749413d9d2a4d7c746411f901a38b2082ce2d279e38b40718e8f020a3a2c9938e9706023a4c13c8ea90c320c0c74c80e71d4202ac0e5853d091251a474d410582c206ea05cc0b908e23a7205cc30104ba0dec00881ef1d4e4d1c4418e2d015b20e469440138d260b9a005c0ad1d3a02e4746800b09ca137c5858ea480173aa40058ea5028604f40a980b91d1a02b474e80131d161d8c08280230052004408f8e97240a3a840be8e8f036211dc716915509e63a7c041915682fb050c0058ea5004602e4746811f1d2e481475080ad0f463a7208fc0ad1d3a047c749861f00163a940a1813d02a6004c7458763004600a461c811b0362076c74741439d52050c05c8e8d00163a942c98e9f02a6047c74980ad1d3a004c74587630c3e32cc3f18e990cee0c1c74a414381aa054c0058ea500263a2c08280ab01ce4c9c7508e9705320bfc0a18ea91d2a1db43f8817e82a7047c749800b1d4a02b474e815301ce4c9c09e8ea11d2e035414c82ff1d523a5430f8f85281e05fa0a9c0ad1d3a004c74585431d4614f40058ea501723a34011802902a606c40de8e8f1d3205f40edd2a31ae105f62f380c101aa4db41f581872985054e0098e8b023e3a4c1b7800b1d4a02e47468153002605f4745411f80163a9408f83051d2a3aa4040876306023a5c99380131d1601941848e99037a1d843fc817f81723a340568e9d0b26212c74f411f82fe02e4746811f015a3a74018801b004600a40178d3b04ba097caaa862923f906e623b8e9c82ff002c752813d01723a340098e8b0ec604140118029005e004475092a309de3a3c06b81b101f638b42c98e9f01061d6a0a9c083161504f601180290022036407380d709de3a82005c02f00163a4c09e830902a60d9412e415380163a4c09e830900263a2c0df80ad1d3a152c05c8e8d023e04743b18105005e34ec30e87750fd6054c8c480810106003474a8e9f08ae0ee430994d304ca1a0c1be86ec82a700bc0bf413d80163a4c0178e9902a604f49938e97060205fe1ea861304bd04f674c80ad1d3a04140098e8b02a618743ba87eb22b6002c74981bf0a9602e4746811d00ca1d8c017918905ea003474a8457060a184c1328ea9070e4b64385871f1311002e09e81b91d2e02b474e8ea90c3e05fc0098e8b037e152c3b1810507aa002c8c4417f815a3a740098e8b020a0bfc1818e951d320dcc0bf861c83733aa499380131d1606fc0568e9d0a961d8c090c61f1872046e3f4942b08ad02e675481211d26004c74581b700fe02b474e87630c3e139c1ed811b1d2e4c9c0ed81b91c5a0dcc05c8e9882370f6c0568e9d02423a4c0098e8b036e041417f83031d2a3a641d68373023621121edc0ad1d3a0484749861f00263a2c1ed836f07a90f6e0098e8b02423a4c1b781b887ab02b474e80131d16041401180290022036407380d71d4213bc2758ea525423a7a090c179002600bc1ea830904ba0d34296812087ab004c0bc95e7005e0f549938e97234e0d341c343d59d323aa40a981b9815a3a7427380131d1601fc0db817d820a1d8c39c413f89da3a8209ec01306de3a2a056c13f00263a2c056814881730c0c1838e971d2a4c9c1388728815b04f471680ad037204fc1b280131d160194017862f234e545412e8ea91d4e3a5c74a83090d664c9c1458e99037a02e49b883c90e7654ea09ec13f06ca004c745801b005e42cc060825d029102b609f80131d164fec0568e2d09aa06e401880230052004409e80d72672161475490a523e104f607d807b1d42136c75240ad815a13540dc813f06ca00a40178011027a03040be8ea7051609e474b91e31d2505f631782751d2504f6008825d1d2609c40be8e96815b02b405a84d50372184c0098e8b0ec6041401884610a7a04f48658bf31d2618bc7548ea7283a06ea14cc0131d16008c0148011053106e601881b908c50a6692381011d32478c1b98e92837304fc1b280131d1600bc06a826502930dbc749413f827e13d475280131d1613540df84ed1d42039c082876309e23a7c0418738827f006c0dc8ea1027e42a4716413f82923a5c01884610a5214f423180131d16041409f85591d4a06fc0a190cb264e184c0098e8b0ec634ecb4a8e9313ca04747548e8d09d22fa209fc1491d2e4c9c01884630c2611843b18ea3027e432cb4a8e930c5e1244753414983723a84018846308c2008c01480110292040441c91ef0b0906e6018846103723a942ac8ea300f64bba139cea50ab213e20dcc0e70062118c30984610a5214f40098e8b0ec6041469d81bf09b6462403f800b1d1a3a4c08e89e4827f004c74581050a7a04fa0a4c0131d160414018814906020c0c17f8e931d323a5423084630a7a184c9de817f8ee23e120a4c0131d161d8c0828031004600a40088d3b01ae20e48aa80d901fa3a847168e8f03621ce403f8e8d023a047c24788611d4d02e604080131d161d8c0828011037a052474b80b91d260c040a9873902fb1d5c75441538026434205cc0131d1606f404080650ec60dcc0a984d509ea02e47528ea90fae47620a9c0131d160dcc10781bd010201943b181050062054c3cf87d522de0a6c1ed86a51d5105260098e8b037a02040328763020a00c40a48e8d02fa3a7c0bf8e9306e606e40a987d522de0f5494c84d709c210247478ea11d4a061c92741b989aa) (ReplayFast.packedGroup 6 0xdec1b28e990816470a0a8c2f1264e01ec7168063254a1d04309936f2cc23a42073c0e7027f01ec0be8e2c81cf0544056932700f638b4031862f27ba072c7488ea5007a09f426d8ea910da0bc413281ef25e23a7c041911a815b01ec7168e97015a3a9c0e181bb1d42039c74983010c5e076a073c07b1c5a09d40dd8ea11d2e070c038813f00f638b400880e71d220ca474a916d0f2245e412882f31d3e022c06b83031d523a6426e856085e7039c74883291d2a3a5c09f916d0f2245e412881bb1d42070c03880ad1d4e01ec7168011092a135c2b08e990606035c46086270d1a3aa433b88c284a3083c179808103763a8474b81c300f638b403180d509aa13d427885611d4a3a7c7548e9904a20ea48df432983763a8474b807b1c5a0c6ea3890d281cf06ec7508e97027e039c3a0914327ca3aa2073c07b1c5a039c8e541bb83763a5a17dd09b0a310bd62388e9a853312ec28c42979d1e01ec716847b0a3a17ac751426d85fe4f7a118c2ff27e5082603d84fc83873a7403d8e2d24d206ee05696f71d4d04fe09f8e93037636f474e41bb815a3a9c30981bb00f638b430981c309e2120c74d8429252611920e1c07b1c5a184c85690d2827f184c0568ea7027e06ee1ed8ea0827f184c0088301276a04fc0a8ce9d020b01ec2e640ad80f638b444180ad0c26041474981bb027e054474e413f860201ec71681db027d04165a880ad815a01ec7168071279d02b603d8e2d051a3aa4441864100f6004410480ad1d2618e40e191ef01ae3a540828303010245b474c918d00f638b424484911d363a8c90c941d26ca3a92056c07b1c5a4f3c03d8e2d0602220c00880ac841301ec71681c3279e01ec9118e2c8387220c03d8e2d0022035423e80ad1d3901ee03d8ea881d7492c74c407b81d63a9c03d86130c32185c7498e9d03863a449b780c101d1070e0758ea700f6185c74e86191d26184c0e180c11aea097a0e1c0eb1d4e01ec30986171d3a186474980e9a1664cac2a4407b81d23a840758ea700f63a748868d5681d301ec74e80eb23f901ee0758ea700f6030c2768ea12506120474d407b81d63a9c03d829700f603ac7538883002203e48f181c31d2501ee0758ea71106004403d8e9301d23a5c0eec0f923c503a603d8e931afa08c474781dd1d4a082474c81b3081e03a475084dd01d63a9c359830d1d421b3c46388c5223908260758ea70d660c3444182311d1e0c24403825d1d421b3c94e883509ba08220eec0eb1d4e1acc186888304da08c4747806b002213a40da81dd1d320c2406b825d01f620d475086cf0413231c208911c83bb13a438f88550d561fbc3d7407b81d63a9c441826d04623a3c03d8ea5036a082474c82991d2e4c9c35981dd10a90a6603d8ea504123a6438f82311d1e06d427480eb1d4e220c136806b002203e48f78e9522da1ca43ca879901ce203c3ed8ea10d56505c35786770a3a3a7c2ec92731be5082627480eb1d4e220c1188e8f0022265474b830322a9077603380eb1d4e220c035800b0f661ebc8c692a5049e4f9474f82091d2210c4028803482ff05fc0c741518c2e3aa2075cea905f63a5c0758ea105ea3a740ee8e9d01d63a840a88e9318720a6217ac0eb1d42137417d8e971ae6039c1188e8f05ea3a2c0d88065082201ec75285df07b21e1c3bf873b102a4c94040800904de3a5485a8e9306ca545217dc2311d1e03ac75080e705ea3a2c0d8806501f23aa426e90b721663a4400f817106363a748d68e9306de0bec6b393c0863703ac75082f51d16114c0a88bc9081903ae1ea831b1d520bd407d90b3003e42948d680ea863735cc9938ea905ea3a2c1188e8f01d23a9427481b11d3a42a42a5801d00a6303c74d832908463a4c22b861327c20d9413042f59b1a0bd47508ea9075a03ec0748ea509d20c6c9098e910a7a08c4747806b0022177423484ed2dee3a5c13d83d90f0e1dfc39d880b219216dc74a871f26723a62234c2f51d42358474e43db8d8e19c21ecd3271b450c6e1188e8f036a03a475242f5875a08c474782f5036a3a942b38e9d06361e2474f42f585ea3a5c9428e9b075a0f642af91de87b30bd474b928526763a6a1d6c1631d460eb41ed83d91d390f6e1d68e9d02c6358475143ad82c63a8c1188e8f00f63a940da83ad2d3a3a821ead6f71d2d0eb617a8e97250a11fc74d42f585ea35cc18682311d1e039c27b800b00220eb474e841102c601ec0f18ea50be61dfc26d83d5217e055c74f9367106a105c4a143d584623a3c69d841103c61dfc405807b1d4a35cc186853d029e15a42b185b70e3a0f5440a806712863a4cb60841687ab020403f89451d2a3a348cc8416875b11cc6c642f584623a3c2f18d8c82a308c4747831b1d3e114c8958e9714c601ac005805325063f4c061821102a23a741188e8f06363a7c04586b505e201ac26c806901ce004417a873b02c63a2c0d884110ebe231cad788aa85eb08c417a42999d3a3a4c14c8e9104163aa423b93e31c5a463411887b305eb3a3c20893248533306c7544279836a3a3a0f7c1bf03824a020edc17d10da07ba0e5d32109f106ee008816f23c505fe1d5929882df05bca47417d891e3a9a0b7d3771d2200f407e8e8f02023a8403180d901824a7414080770e8a097c9bc816f1d2a0bd48fd928082a73a2c0de8808828711ec24385c281d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38b401b8161246e02d48708102816b002c0088157000e036406180bd00f638b469d8101205e3a5c85296a11c360bbc300870f01d63a4a01bc00700f600dc056d33f02ed00de751807b25dd001e03d8e2d000e3a7401b8ea1015a02d427a8ea5036a06fc27d40b5816a00dc75080071d3a01ec7168483274502d605680371d42001c74e807b1c5a02d474581bf04e502d601b8ea1000e3a7403d8e2d0abe13e2056c0371d4201ec71690d3020a3a5404480371d4202d40038e9d00e202b40738e9305da01ec716932700c60044214811f22de020c74f84f12672035c74c8121080242fa090c0071d3a020c74f84f12159047e0828e95011200dc75080071d3a01c40568011023e118c99c80d708c2100474c411fa31a001c74e84f11d3e020c08f84650c26048208fc07b1c5a018c0569327016a039c74982ed000e3a742788e9f01061d643bc827109ea3a949b387af006e3a8475486b5063a102406a81051d2a004408f8e99027e1c7420292c106ca0eac1dc824d24a23a3209fc53d015a039c74982ed264e01ec7168063016a001c74e84f11d3e020c3b087db102609c401b8ea11d521ad48bf82b709ea3a9406a81051d2a34ec9b186a91d4619d42ab855d2d71047e05680e71d260bb4993807b1c5a018c0038e9d09e23a7c27a8ea526ce1ebc01b8ea11d521ad491a4105806e3a8405a80071d3a02b40738e9305da01ec7168271264e018c0088081041e1ca49b886130f4220442418e9b08524bc42318e9f1d52035433b86b5223a0a6c35484090796476c74c4037800e3a7403d8e2d015a039c7498271264e052430990af1d3600fc01b91c50fe500de0038e9d09da05243098463084200dc74f8ea9002201c409f810526723a5433b811f1d4e02d469d8499095e486c28c4149806e3a7c75480071d3a13b40088071027e041499c8e950cee039c74980b5015a0bb403d8e2d04e245b43c887990fe21f6c35386af0a3212bc24d413f806e3a7c0418121015a039c74982ed264e00dc74f808300f638b403180b5000e3a741388613215e3a6c01f911a824302d405680e71d260bb403d8e2d04e24c9c03190b0823f00dc74f80831d52001c74e84ed016a02b40738e9305da01ec7168271264e018c00886b30c320fc474c8105183a4a9443283cd0f5e37b2082ce9909da00440de81c103663a2c7528e8f245e159c2f48f370bad00de0038e9d25e2184c0738011000e3a740389161015a0c34754810506163a64218808b09da02d474982ed264e002c69d90bf219e14f46598e8b0ac6159c9b98733006a00dc0828e99000e3a7485f80b5015a4c9c0738e9305da14f46598e8b0ace3a9438f81c100f638b41388063119e446a082c0071d3a10c427680b500e201ec71680ad01ce3a4c993801126723a5485292f10c2606ec6578e9b090e3a8c2af96c31d1606fc75240b5800e3a746fe8ea1016a3aa4271930c816b00440038e9d00e23aa42718e9f22c2135405680e71d260bb4993807b1c5a09c405a81531d324ce42c290be816b001c74e800b002237dc0ab856713723a92003c00b0022001c05a811f024214f46fb8156800f01ec716800b002211ec751813f000e0d940828e8b02ae156c0b082791d49041600380e70291001e0738e93020a3a846de807b1c5a02b413882ed04a6450c3a087990fb61fac09f93271d5211c474d847b1d46499c03b8e91000e14dc22b8e8f0a7a058474581bf1d4a13bc85d936d0d5e1c74355413f81ce3a4c6de80ad05da01ec7168271264e002c008811f024214f40ab83651881048609084df09ca3a7c09f8ea4824302b40738e9305da4c9c0908ea8827f041475084ef00f638b4238913f1736145a08fc0ad01ce3a4c03d811e81cf01ec71681511d4206e40a88ea101ce035403d8e2d027e234c869413f82a204fc750415181ce0c1474a8ea9015a4c9c03d8e2d02a23a9c14586b302fa3a448c086750cee3a7c5e7943882fb0544753821100f638b407380c700de002c2448e9b00be00d421493ce82a3039c1828e9501020c2474c8ea905d202b403d8e2d1a76054474e862f235649ac97884351d3e138c33b817d29160d94a3f83791d1606f439a417d9d2a4c9c03d8e2d1d2209f4205842e82a3039c1828e9501020c2474c8ea905d202b4993807b1c5a018c27381c302a23a7c5e7842b097619d4225876700be1d7c74887a12659054607383051d2a3aa433b81c302fa139c1848e9901aa02b4993830d00f638b4031815103963a44acd83cf081e1abc14b41cb8422017c9b4948a838701ec17a8e2c82fb039c18283091d320ba406a80c700de02b403d8e2d0c5a18a412d825702fa3a7c17a81bb85325aac5e7417d9d52139c74a8081061a01ec71684950cee1a340a88a8708e23a6c0be8e9105be0ae452c417da64e01ec7168063001634ec02f8ddd048208fc1a182b71532102c1e8911e82a301ec1438e2c81cf01bc056807b1c5a00440738ea122c23a7c0be8e9d050e05420bec0e71d4201bc00884ed01ae00b44418ea70c5e49aa0a8c0e71d4201bc008849502a23a94277873701ae3a54754867702fa13bc03d8e2d227e14720bec8831d4e1b0434488c282a302b403d8e2d08f63a8c7548151036a06fc74781611d150546178842709be020c993807b1c5a018c005801122de1d7c3f287d902a2210c22b8e8b1b06) (ReplayFast.packedGroup 6 0xe062d08cf8845f1c1c117437d80e257da179c2f305ea2ada1b9c43308c10ca6184924c863712dc25a903885eb11049ba42f3888a4dd2078c0f101510ae634f9654855b0394a3184112e110a6e7cc8ebb057a3e7214cceb51f120af47c34297834e01540d2429580b6015c0d4427980c609c4176911a84e702ec062820684cb0a4cb024255a1024194129c4831d05045608a955e84a319ec9c783ae849f0d047b6961c849b03c4052c0550149086eaac9586841309dc7e842019fa209d41348e4883df17040f341db8d2250220e5c6d9213502d605a865b2b2d070e01989d7056507062529254837b181c99b402f805e006c11f41bb99ca18320dcc693054e0b920d1ce430bbe3a1a0bfc14b069254ca0bec697064e1b420b7d44d24c9054e1a0813306c105460a7858d027e096493281510a4e11742b841518286052602d805102e5050e01a812b26d104fe1a0962c827b1a641734121811613cc9aa400d801a3b6c76482b91da5047e37186eb070d046e7408e850e3e3992085c20d090639ca082c5ff0cd1040e34b86990a3103ae5db864b1779039e08090b881730a4cb5640b58cb61842057c693054e1a2a03dca330b520a5203ac0f50145013634c9520806f1ba4370838480231a742fe87a4801f146c1b89340801b003480982bd1fb1003615f82bb1fa9002e0e681a2801312fc975801f2b25001e34c84d2800b1a4494a4001801a3a2c03d93ad0002001c07e8d731d2d000600380011c260034745807b2849000600380bd017601ec716800b1a7600240008e93000a003c1ba837d050e0a0474b8e91042202d405c8e9a801f001c060807b1c5a098c88a8e9104fa0a1474b8ea7020218bc0dc8ea0800b003c00480011d2600140068e8b000e036403d8e2d00c6446c001803d0e723a441b280ea800b34ec040807f1d2a3a3410c83b926364a9ca69400180120034745800701b201ec7168011081200043a08747006e1e1474781b10c2a0132000c209000e036403d8e2d00ee003c0008004806f450c3b5800d1d16001c03d8e2d001607e4418922702790046104800900220014007c007001a3a2c0d88e8f267e06fc752807b1c5a120c74d87a3091a3a7490c8ea2800b003c74b8209001a3a2c00380d9018601ec716806322de446ca17918d000a14f412784550c2601d2008c00d1d16001c06c807b1c5a020403f80af1d2a3a34a248796801f0034745800701b201ec71680fd1d1e06c48c24009801a3a2c00380d9018601ec71680631d3206f401b8e9702023a840048e9306e6499c0078e9080130034745807b1c5a001c01b8e9701fa3a3c0088e9901b2444c748803d01ce217c03b80092831039e03d8e2d22263a44003816f02023a8414291a71d4e086c31685b2806f004403d8e2d006e09f413880e71d2208447494037800e036403d8e2d001a3a2c74c81bd006e18f47494037802201ec7168037007a3a44075c211000e02b6060825c806f00347458e99037a01ec7168063000e036488d80111d32003474580810002002474a80371d22084c07394190159039e00380c100f638b4138825d1d2502b600380d900f601dc71640379d3201ec7168009001a3a2c0de800701b20db407540119d3200dc74980ad00223a6c00580811d2a08640418e9f000e02f448e8e9100120d940068e8b037a036403d8e2d01ce3a5c075d12d22665982073c00d000e01ec07e816c8023001c03d8e2d00223a5c08084831d410046056807f1d1a00241b2800d1d1606f4003807b1c5a002c00880e7267e3a3c207912d235e1dcc0c887d902fd039e03d84831c5902b61b2800d1d1606f400380d900f638b4031881522de1dfc8ad80ad001a3a2c0de800701b201ec716806300160044750933f02023a3c74b9147081e305c74690e5009902b60068e8b037a01ec7168365015a1cd474b40b584223772056c00701b201ec7168063001a3a2c0de916f22b60d94005801101fa05bc747870f228e16cc7468349218244ea007c0ad22de1ce48c6800f0906095474d84770c2642b474e40ad800e0404750807b1c5a020418d8e94806f00341238382801b001c00681011d4200dc03d8e2d091a3a8c2af81b8801b00dc0568e9d0abe3a8c74b800d1d260bb403d8e2d04e2001c06c848d1d4202d40a187850c262fca05ac037015a3a742b38ea50abe3a8c74b800701fe3a3c0da85dd07b102b603d8e2d1d2e003474980370a7a02b4752855b08f63a8a056c2ed00f638b4138800709ca02b40da83c51d1d02b600380d91b7a046a006c037000e01ec716800d1d3a157c751848d0159003601b814f1d2e001c06c80c100f638b400687412cc221dc748400d806e053c74b853d016a3a946b98007018200343098262801b13943f0800701b201ec716806308ae11dc006933f04f2205205ac00700f6002c1e2927c806f001c06c80bd017601ec716800b002234ec0ab80371d3a02d474b80e71d260dec1c083791d320bbc20582870a061d043a487d31e061cec18b80eb1d2208446ee82f481d70adc20582ef06ca001c06180c100f638b400882b902163a5494e8219055a3a3c1d582010e960f5a073c0371d3a36f405a8e9705da01ec7168271006e3a74005801102ae37dc1b2800701b211c41298c411d3611dc8a180af267e1d048538e8e816b00dc74e9271000d00de00380c300f6)) (q (ReplayFast.packedGroup 6 0xbde0ad936885d70bac02890b301f611cc7ba409182c605a47988eb11dee01040cc841101210bae7bc96a520a102c615b80b7016602c402890b3042202b41b280bf216e1ce43a8880f05d6204440a96a502b6058c1bc8147077a3c6c1908fc12086408c0c78eb722790bae17582f705e23e847679011253e05a478242eb90660bac8118ed51f4605a494f8f069067410c76e8fab02d24a7c7864815a16e204440a480f80a242cc060936f0c520844056870f0c2602ec85b876900d6203c4088813102b3d341758f569027014485980c126de18a410880ad0e1e02ec3b4806b06f21bb2408d0b705fa0bdc1788f4b2d4a4032407c0b701660d942a181410eea1fac22b84212b521bb2406c80d206e0bdc807480d85d60bc480e480b8a961fc203fc07f22c51fa634287e89013021c3764807818a373420147f58d661ad47dd45718e2215c4a0986eb0fe9200683886b520651fe655e8c9d0cb232623aac30f062a2d0a04ac755012912ce7779087209e3c6483e80e105fa12ca3fad47f2a591fc63f887f518ca0e6455147f5872e0e5456b47f1950230041d08bd48fdf1c3c3f6c341070d1fa6a6982e28ddb1bb43f3c52d0a5600d23f1c7e318262a141d08bd88fc71f8c576839518ed1f8e1cc8397154d1f863f087e313e60e6450a47e3872a0e8450147e1936e272c1cb89ba832f01040cb47db80a209023eccf671ee63abc7938ef522923dea259c04109651f5ead28c4a8fab15f42c38ace8fa71c3c10886350482180423447bb87322f723d8caf914b60c4c55747af8502518a199c0fd082a0cca3d2cba906b230d23d1d5891d0d1e863d081af036e3ca23d0cf831e411e7e6768cf284bf2c741d08b4281d346b4317803301d2030412f43b7839a0edc4b647999912111464b4797a3d6295a3cac3e307791e461b789a48f1341b480c867720b51e1e0da81bf1e5d02b605690b28eff0dbc7b0477d80d6013cb5f477b845208ac58247798a4a15ba3b7d2e121f20ffa3b5d5cb0b5228923b3d0830d6640ea15dc04101be0aec0cb476383a2071420d91b8832f04240cb92308ec3017c10882412a2a1d7e1a0923a896b040428e449b896a126a3aec6e50dd218da3adc4cf28a6132a3acd5811429001625280048eaf15dc0b8474ba536459c8b8473981ee45a239bc40306061b3239ac65b154d1ca65f083991561177e46b89da89af036c9cb44b38966135c3b7428988921ca417982890bbe40fc13d8fe88bbf177c2408fc48513422414490468e5341ac7d985df20c10ec61e483b08e3f282c2d485a1141d1c165768c7707362eca36ad59f073a56720cad27f0b760652368c5bb2b591b0629281950b2d15b65b1955a832b149497d92910ad906060c081948d5b1b9436f86eb28691aae08c93488d531ba437294d30c6d1a9e873870518491586907856088eb11d44ac46a5894236b2345c68f1ca919ee373966c8b87170c79b467589be5012330c2cd262119361688c868c9703e469e463d810a4792316c5ff1fed189e19392c48c470c0c47b461d8e1a457a30cc26917fd18560378736849b1a5cb2e41a1834209322eac7090ba9181e34792948bfb01ac49045e78dde3b022e6c52527f917261a98a5c8b874fd4ab045b98dde4eba2dbc6f318fd16d61a595d28b67196cabc45b1a17e51a4267458589e24bc485f855713ca2184b06456980b643da106c6e3290d042e085820d08f611cc2368e6a8217042c2b4848708fe39c22b4d055091a39a2085c10b20ad159618482628ac3426c19d45498d42147a249c49329c62e92111c2590445124e5df80eb81d6124c2dd8b988a334c249644493971615f42b084f909262f0407585ad0a32580c8d18862892716fc075c0eb173216342f7820309f103ae5df85492a2603ac5e086fd092614645de82030bde15dc5df86612576215c39f85190aca2ef22a4d4a116fa23ec47e854916de080c2f88b8b0ad24b24a4f456987ce0f942874565a452107a2a4cbbf074229c229bc1f70be103ae5df80eb092713dc2b085f081d714645de85370aee45349d98b99176e03acaa388570fda2e2c2498445175d14de2f7853704062dba29bcbbf0a921caa28cc5370a3256c42b0c1f713d616a45c545198a32143429b45498e16532228cc519177e16245c545198a3215840e481d5083613e228ccbbf0a921b243208519109e425c2d685c9178243f41e3889509f115862a486cd11f623f487484f88abb17e497445498d2a14dea508b7c8a333f2c5e085c529262e62085c10b20e1140e02f8901048513f62248d77089913ee30693a706b113e640094d914e20e845b744d5a98e13545ee839d184513561c78393190112d625a8d0d0d46344225ac69f0d42342a24ed4b32ca1126e6878d150d3a344a08ec349023a23fa24cc4ed01f601ac180944510b203a469e80190e1a4d6c951811f0add11a60b7917c889717443954435a7fa12a406b84318b9e079a217c5ff0c060ad2207c69f28d64eaa206c5eb0715100602e844c87e319343114359867a0d621edc1892b4d083e107940087b30f741a492ce87af0cfc42343d5844a53e21e8d14124c90f3e87c9265026647fa1e6c22d10321eec36a860c878b4cdc37392d2806f00dc31b42099dfe3e6c7648f3d1fca3f9c259813a8403082410043af888a110c64643ad9862168461a43a9999a) (q (ReplayFast.packedGroup 6 0x13c00d864b0ea204ec0c786c927b24c5ca30413b8d9e1b2408fd19728c1047635886b7208502b6035815f02d602b4044808b1106485c16f800d11ba236c46c84450f1102b601a80d70a5207242b740139d7206640c98eb280031d44056825b000203e4a8883312166006400d804f0226004c0b5811d01a613c427a841b07ba06ac0c7859a823b05ac035891f016f0f9c20d4013856e01ac0098461123e053c0f68170802703a431996db09da13c427a845f002605c41bd841a8027057c20a820303ea0e1c08e8f230fb215fc03281de800302b412d875100d25b6c074806b00260dec1ba800101ee05940b581c721660d8400c80d709da13c427a845f0bda044c05b8f0b1eaa3f64820903d208a0d5c2ed8541172502de26681130afe3fb4832827b05e502c62bf8e228003004c056837504b218c4319806901d202c41b080008163013c0b482eb2166107c07d81130bea388c6d28deb0822537a000c0ad00260dec3a896db01d201a40b8800101f6429427687b480030dec0b8837506ca18c408980b7000202c46f58fa91e163d548188585063604ea05bcdbb0b0a0822058c27b016e02c46c38f731efe3d9c2c284b70d6a133455d40b784f63bf47e287f506ae29ca058c065057e09ec03e841103624a7c78a8f1f09ba4472000cedb00023b0c7648eaf082206c413d914e80f30a0c179401380d202b40098461018642cc0a984f5214a0b4c20c811301d217c42c7857f2c2243aa009c2d300d203a4b6d86330c6202b412d841904b20d943a8806b0a7a117c0a792d925b6047c36f834905d605c42bb858d0ab242ac39980792166006406b80b10d52004c85040b183ae044c16f800d016202dc3cb82ef0282134c27c8afd21d6097c34f828882831a6c257814109f22bf412f835704f64d1458142ef8d0e1a440c18a1a80f301ac05d80792aa90bae02791910ef90b4e056825b00d603dc0b590b300320b4c22f93552cf10b4e074816b022602b40af811f0c660e1c3f78419217e118427a873315fa42142bf81f7023a167a0efc4b3210102b632580ad0832192c184825d003a42cc07b841e815b01a40ef80ad009e4d820efc1df08c25bfc31985251671077e06a80c31ab106ce3d682c08163000403e80b11e1e3c7c77a8efd09d20bf406e915c82833e6c77f8f3d02763b22089d6970cb651e43338aea816f3b8c7d8929f1ecd02c67bd8fc31de24a7c78e40958e56101a034c05104221da485980ad01824dbc034870f017601ac3ed8341086611a2048d0b70e72107a03fc0950a0901a61088051015a42cc060936f01f602ec39c876900d61f4c0348813017615dc2b885f50afd01a60488051216603049b7806b0176084405687d30c5203ec06c90b70e721d44034806500fe02c408981691dce40cc7db907700fa06c4208880109ba02dc8a8411380a208449b480ac816301fc0348051216603049b7806b0176084405687d30c520d9407d87390ea23b948388fb502d23c4405b929e80ff014485980c126de01ac05d8211015a1f4c3b487510e72036407d83650e1e18a4048811300d202c403f9368816f0adc05b407f82d2420c7dc8ee90efa139c0d8807d00fe45747c9854b20fe164c2c8843a82271da4108875f048102c623584d900d2024402890b301824dbc03580bb042202b43e986290e1e0d9406c87390ed209049b4834102d220247d78f8f036201fa034c06b00a242cc060936f0176084405687d3216e204c17b806b00a242cc060936f0176084405687d3012202c4175881300d2014485980c126de18a410880ad0e1e03ec06c80bb0e721d443b48ead1ef23dc4796807d09ce1ad40b8877d0822044c1ba842d08d63d92089c7ef1eba08ec0d982b722a102c685b80b11e9e058c81940b180a242cc060936f00d602ec10880ad0fa618a4387876902260adc05841138122014485980fb01b21ce43a881131ed63dbc7958eab1ed205a435a8ef3224610443db8752822742dc39c87512d4a056c0b18fa71e263b9c8268fb7033258fa048d0b70122203402890b301824dbc03580bb042202b43e98629016e0b4c38787510ed2044ca6987e90dda12acad4411381760d2437640b780d601441088769015a42cc060936f0e1e02ec058409180d601441088769216603049b780bb015a1f4c314870f012202c68dd83410dd902460358051216603049b780bb042202b43e9861306ca03ec85b87390ea20adc04880b103be0bbc05b87510e72014485980fb042202b41b282b7028203049b786290e1e02ec3b4806b26d205a4089905106ea377423590668283420c7de8eed02d24a7c78b40b7816e02cc1b2854302821dd43f58457084211a412041dfa07e11cc41940b180d6014485980c126de02ec10880ad0fa602c438780fb216e1da417881df08e611b43b0902c83bf02440358051216603049b780bb042202b43e982b70c521c3c1b290b70e721d443b481df06ea1bb20efc2f105fa3b5c7d29027253e05a47844091a16e024417e82f103be0de4b528163204d0de60288211015a42dc17bcf5305d705a49b441df81220bc402890b3056e03ec85b81df08e63d420efc2f105fa02cc02890b301f642dc39c87512d4a056c76b90251f4a3c242f180410332077a048c051042202b485b809105ee3d5a048c051042202b415b80b30e721d44177809105d6) (ReplayFast.packedGroup 6 0x1ae2228972802f005c011c0251191005e00b8023002e032c10482ee802f005c06580250875005e2bb800f00e201bc00b806d041a080ca1b85f1259216b41e385bf019a23cc7f793ff017a01c4035899f0c9e02b2066c3c7170243f4434885300e201bc06686390a89033601288a080db221c2bb807100de163c196806d0aa223cc01383c71fde16b42a380bd8b66218a036c501297a23aa00bc017004a033c06680bd11420e4c45282f70e361b1408183308047003c036806b1321005e17e800f0636005c10182ee802f01b40358023002e04dc0b6431b801e07d420f800e85fb0bf418d93f925990dc634892cc8637441c00742fd80e201ac17e93ff02150bf600781e5001e01ac036816d03ea0834177c61b110d0836007806d00d6080c0b641e582ce107a012c06f00d600949a681e50a0a19ca012c06f00d6005c012820d259a50441fe8200841b0834037806b12060bf41c88201124a504418d423b8b1a0822106c20d001e080c1cc839f0476032c1b8800f041a080c1cc839f04761264932423b801e238c17b871b083e08ec34b82ee841b08349c1853d110e146c1cc85a1001e24442a893e912c60f1c294897a841b003c037806d00d608342c78475073205d41e48915050e09d42a884151fe90836443839927da0e7c007807100de01b42a893e9027e083496f83c71212587c2d6866710c514a62d785a110c619444b54045a2ca0112282c017004a0bf4169823e8933003c00b802509324b3226cd30b083512ce1338d228933107c1fec2d9047d0f26035806f1ca601b471c800f2c1209bc1b78e5f122a10542a8423b819a02f4037806b002e0094198823b0d8608021c3c6930d0d0de634a92cc86370bdc38d42fd802e009412042f780de01b46ca42ef91e601c4037806b05b208049d2866a83cb0bbc13a93ea83c3079405581e08197003c036806b03ea032a104c00f00da01ac1018174827b427ca0640eb814204f2065c13102d9009e038806f00da083496e400f841203ac0138397001e244406585a910e9032e036806b026205b40fb8500804f0824075800f019a032c0138017124a0de41fe893507920bf417b8471089a01bc036831b1eb10de61a192ff070d03ae00793ef0e1603ac67d837921f60e1a1bcd0c512c615dc87d837912d616a44474379a1fe214440c8378887710ec4384379844a59244b385a9111503ae007820901d643ec1c3896300da01bc10688f30b720e8421d837888eb16242c1895e887716a4458437980e2009c00b8881111e22142c48455089a222c222905681d701b4035817501d607dc1048379070f225c2d4897486f30e5c1b8c8750b522442075c00f00da01ac85e400f81d601b403794b7041a01ac0b98175001e4fc4196834983364ab2007c06b01d601b40ba81730046005c00781f7026d03ae036806f296e0e0c1e388f3041a0824012838719f655141a483890de21c441b880eb073a26b44ce898312ea0de421d87fd212e1c941dd935d0b5a269c35189a10d1e4ad42cc931b0d0d10ee29185770a7611144cb40eb8aee242448188f90c9e443c35188eb01d6169c0ed88e8870f0dd4196437980da01ac091812502da07dc44b43758e164ee2196c8b70a350bf6038806f00da0bf218dc36f1ff10bf67fd8f5a85ef01bc036806b1c9e0dbc71b42ef80d64fac13482eb84de391a104c2eb041219ca175c209019a02f4037806b11520cd49a642d38d2e4b32144c36d06d63d1a12fc77f1ffd082606680cb0512252c169890b2ade2394104892d07fa097c4ab83d31e7e0b4cab788e512160824496825f12ae0f4c06580cd07fa01c4037806b004e005c7fd836f1c9e11c42268ff884bf0b4cab788e50412032c06683fd04be1cb2104c34304110b4e12f80cd019601bc036838907064fbc1a484030e5622dc2df851a8513097c038806f0512242c479863e85130a244a8425f92a2097c4a5870f05a5097e4a8825f127e1c44169c90b05130e64454425f92a2193c36c806f00da160c12f870b0706255c1e3910f0d464bcc4a6425f8dca55bc4728209a5fe21ec2d4893a83bf1a7435c41d783f2336a0e4c2ab0785064e02f927a82ff05fc329865f1a0505fe576864715e502b60568e7f1ec641ca0aac1ff083d0536339863a82830c1c35640ada8b211d473b401bad0e4a32000c0010036050407d93070002006c0a080fb08be18ccb6d80e900d205340af816b093205540158019010a031c05641558002006c0a6845f02d605040aa80fb00d605fc12d93592cf105fe000801b028203ec859801d00d205340b5815f093205547be836104ba0c2420c8c4882ab05ac0a0815f093203ec07485e916d256520a6c0010036050407d845f01d242cc00c815502c6159c0a691e30d961a542f7921c82ab000400d814101f6117c07481710b1a145c34a81550c961b2a0aac0010036117c0a080fb02e2163428b869521660064074806b04b6035c365825b08be05c42c685170d2a02dc19680430e35050622f80e900d61b3c07c83010c9642cc0a78019009e05042ac935702e1050631980e90d9e192c03580f908be0c04859801901ae05fc02796d50c624ecc0a0816b0326055420d832c83270dd40bd4141829e59e43118170827705ac2f8401b8002429423080d50186034c27a801b217e166a009c0131df1006e07486cf2166)))) (q (q (ReplayFast.packedGroup 6 0x2b6c15485a7156d21ee52b8ae9017221ea46ec6670cb62372261c4c3089123c61c994b891d700dc3338a8491d32fc42d489fc91cb07fc32948e380b64b8246ec8dd006e196c54248dd872629b246dc419083607b430d48d987f6475246bc05700b606aa42ec85d2afe278a469c3f927a517162e285f0919f17c40b385ec9193080c8838631883617bc31885f4918f2acc2d589be918b169c4de48c381a2230605f833091770e7c5dc48b795ba1684562489795c2168456447d58faa225a45ac5a9137522c62e085f0911f144c285926091170f9c447486d87ce22c2400d5cd05c51cd60b9873902e11b3e32093d48c47144428480d68a2f030c06982068863169c50f425b8b52290a0aac39d172d046e019801f047d03c65d0839f15b502de568839f172901e60f481831f9101862928430806f16cc08988830c821cd403080370a26142c1018855016e035a01bc64102261c3c39a8061110600dc1f283e700f218e431a837b0dce03c40fa81550ca613bca7540f18e6a044c3208061006e0f941f380790c721c3c31a86e706f6220c07894eb02aa07fc08d80d682ab05c40ba804f215103c644186410c462da44454079910613b428b403782261cd43208061110600dc12d807902aa1444078407982261cd432093d50e1e22d411e8061292213bc28484ed10e221b422486350dce53ac7ee80791fad145e40080d682ab145c1c5957c82371424445406182261cd4320806107ca0f9c0aa86cf082a2de439a8061022619041f283e702aa1b3c20a86c90d2a030c452811b116e563427a845f0b1e05f41bd867b0b2d22de061870f0c7218d41bd86e702fa53ac2e5858e82fb05c40ba812f2165046e08986410d921a5450d40618e6a225439a811308320cac191888300c203c6a9880d680c31cd4320811302fa1c3c45a823d2702524444186c9006e106c34a80f110e221b422488b7023618d4b3b815900c1046e27a845b0002046a030d677028e057c03048b78e1e05842c796771b110556441861b02aa035a45ac34124ca52d41c248b183d2106a454c5a10b4e2ad2452c68f0d9100de387803691432bbc1cf8bb4912f2afc2c08ac0911f052c1c1488b8cb6287239ac73506821bbc3878641111609644478601086618d2447c88308d1222e1a086ef0e1e220c32086390c6e10cc3018468910f2adc2d38ac2910b04cc11f45d78bae073c2ce488185c22034171406180c21f4a43dc65b152d21c633388708e6b1cd41d0839d0cb629b243ac6b1025e05b2438c65b15dd046e7eb848902351cd6333873490db199c32d8589158521a632088658d2a568a2b1c6e70ac63fba430c6370c721804915485d8b525762413c7110b1a053c413485587ca096c20b88538e1e0c0c01b434d869a59ea426c5bd0b2e317c89384a70952564a425c2c1257a4892422ccb10b5228ea421c34121f220de2f1835c906b045409587b690671bbc929910685531a5428682a8904f16ec3bc481f8a1a17d240ac1fd22ee4b2495b930b03aa073489395b1034e0a5c97548138142069a408d5152cd50bbe34f82ee8a3307f49cc8519225d203e1cb8b0e89e34f6c2789294901b015c12042b3a6e60aca404c32b21dd200607f86528ffb16fc9d447f5902e209cb2a47ef87d2440c3b047eb820245da3f4d2eb0be91f663ba91768a53031406880d3039a071c29487d9098e069a00dc5d5003515c62df953c801f003c2b847e7801e5a22376c00f0dd91f6e00787e68ad3003c2b44435801e10d2234c00f08d11466007851882a3003c0a84143801e050a090c00f0241045600781148fb3003c95f47d3801e30123dbc00f25a11ed600791a0849f003c127401b801e006a3d6c00f22c11e5e0078ddc8f23003c549477f801e55523bec00f13011dd6007891e8ec3003cb43475f801e243a3a9c00f24d91cce007917c8de3003cb0946b1801e4bf22e6c00f0b991ab60078fd28d53003c5ba46a3801e56f2287c00f0a1d0b1e00782c68ca7003cad74651801e4bb2327c00f23dd191e007933883f7003c0fd463b801e3d7a319c00f254518c600792468c47003c8ba461b801e43a22f1c00f10b9035e00780d6806b003c01a45dba83e4bcc10f459f8b7e4b1a2cdd09b241e2cba110c695094a07040ed82210dc20cb2054d4812c4202a22c2c5bf1451154637792f28a8f16fc9dc80cb0e621b8c3859343263a4ab22a2c2252739150e29c83cc8a53003c069964f257d146e2df8a292135141e2fb81da8a0b080cb424501801e1c1c1178d3e89fb04c498a4499850e394223ac5bf29dd10ee377834106e50ff60078205224e4b24283968687930ad4196c3070e590c6e2ff968285fb1b340219242836706cc9ce42f78d32028417242ef8e7e24ac35d42a78c9208a418781b38366207a11dc2a72a9e02ba106c4fd1075082610483b925a5082634884a50d1104b60c483c0819f129499b92790b35033600787e7127200d2065c6e1277102f6007921080e30fa49c0406f8b7e17ba036c00f026a04b2013c0fd05fe0cd2012c2591789008e3c88f331e69005e38393b8801f005c1778017001e032c28d4017804a005c3208023001e083409182090aee22d445886f70a461c5c42887ff0a76111445d400f8476221c01180170c82003c280806d11d6162ca5e855127d2009c1e3891712f501b644380cb0c35) (ReplayFast.packedGroup 6 0x24394849d03020c2c3334361918e49fc25091210b7616342ea86c086432fe42d48a04861723ac0fb8131035616348a684fd06424d2c2dd927f0a4a01841ff85f32b1a564c3d69551006653e413082d105ae0c2a0c0c009030223a425e82a900121ca424e81810ada0d8448788c70dde490c33c85a91272273c5008a0506264d1233cc0090302199e48783a114fd12f6004849d030226b21b0c90f118e23f44d68667097a0d84112880f19a512f62df86ef02ce4ee42f686e3097a165a333c5bf00de5a14ad8857709ee1c5c66a885717ea2c1c2efc73f212506060048729093a1bbc15481f7026206ac2ef8bfb17e2253437b85a727ee1c5c5f39243109e199c6089097182a060497b4667a41a5a122efc49d0e520aa42b68756893b301c3948009055217ec333858d2b7e169c2d48b630bbe16ec93f86d12976125426a914d09ee127434f86788ccf002433386f713791d5e0fb813129f2069411293230eae334a478cb070b422c22394c0090e5216845eb83a115051ca60048bd307421ca233fc67f27551ca60048a7e8adb1bdc3f84545810a02ec0638451866a0b8a004c39715560e5c00443d581120214172400980120e642a2400987aa15b422881310e5207dc00447298ada53e411282a90df2537c669893a87ab15b49db83d48e434a1c496456d8ada0e4c4ef85a916c915b62b684510df20aa438a858d03ee4e2426a95bf093a1c84aa9456d88a20f5438a858d0da113062c684c087ab11441ea856d0e5224fc475c1f7026200260d5858d24fe16ec00494ba8e530e5c39447bb87322a7a394c56d07aa1144154891103ee0b4c3ee81310df21ca41cc87bb0fc653e49708a8f044a595a390c84f212e215c39f869f0e4223ac35c456d8ada1be415488f12ac6110c6a343d5872e53741cb83d49303260462185a3189d26062d085a718890f564f0898114121be415483d519a5278610d85a316c511461cb845089fb07dc27e49c58b12160c5c149bf8b06329a4b9c5a7164d255e57f85a1160116064ab8b830b022e124b7cb5d0b422d7a2a2c7e10b522a82228c54508a2211e50885a918a111464df85450df20aa4228839915411146228885112e61c5a228c4510a4625ba228c5fb1032211c9ce833908a1270e2fd860a8a8b15140fb89bf026206ac0d2932316a926fe37c88f1137b3354adf49bb87a653fa2a2c6f90552423c1cc8aa50e2e214440c89bb0b4256fc628854506c526ee09883930b422d92013c0eb004e0bda4dcd1152a2a4aca356d4070d5a01324dbc9f30b562f424d6d3b7118d269e5eb85a117a5214e34f934529fe502c71d86b88cff089421e867e823304641af48098d2a20223f7c30110a516ce1f187ee82ff16cc0bf46a78dee1a9a47ec6e511f9009630180248f5f1434af5433386060cca355c03d0f5d05061da814086ef0ddc35541518e1a05420a1c14304811ed638887b4934b018c88d427981ca09e2127c6ef049d1d4e6e687528bcf4e142f344358a4a10d2156c28705590bd625782f485f30be465949a1891e545a4cfc6931481246607f8918874b09a41d2458b8b1656da33fc2f70cfe4a3a2c5c5890b162cc24cec5890b062fb24cbd06920f211c474348fd8dd623f4956499583f606924c8c6012af5201e0638806931f14943db4989acb633da4c1ccbd0b4233a2407c5830b12203c5f64981988e168c634497b97e216846014975a042474c804496f92de31324b9c57d12df16a4506496b960e16a44e74767873225aa08ec11d0ecd0fbeb7885a107dd01e605f8078915322a456085a3156525b65d185a1171125aeab98b56866f0b5c19b4967840622544b1d48303a205d23ddd08d0f762ab24afc4ef276524e64fb857d13f123b647685a10b5228f2476ccad0b4a28b2218c93911da10c24accc630b52543a479c8f3144228ba479c5a90b56322a443c88711e5255e2c3857d172525462778094929b2fc42be8bfa929705dc0878174928b1bac37293d10eb9067e0cf816c906f059c970418b83161672400c6971002189a2eac343106e4b8200dc5d50035250e4e48a59011e2ae20fcc419083607a430d401b803602fc0fc865292770e5c64a8c68916322c449d49018dea240249fc911072e231a49dd519145524e64768a2c926b0edc0e6892da5f20d7a495d63516f524964928be50b4e2fba492c5a30b422f8a490cc730b42316a38ac7152b7d04d61ae8363026a1a8a48fc6a300da0d7a48ec39d17a9245648a8a350b4e289a48ac5a90b563242488d5c70b5253da487c9f30b522f4a485c71f072e170e2e18bef0b4a27da458c5a929f907c60f888b092132a343944903918e240c484839313c524262d5839316ed240e2d485a707262782463c8c717c616ac4fb48c78b52169c4fa48c5918e16a4462484599622114655487b90f6263c56042a9855216ca480c6f70df22ff247ec5bf076e1cba47dcefb282a39a42408e7091f30e744f948f78de61c8a479cc8d0b5628c2475c5ad09ee52ea46ec58d0a31221e2d485a7144521ee2d485a113851c562d0821a8bbf177c4f9466797aa0e745a645c38b5225ba154c1130552190444185c30d2a196c33388868553044c38a82a88d9f160c2c48ca285530aa432d86cf006e1f8a154c8dd0cce196c154964110e32b0c2d489c48553196c4758667158621c443d85a10f96)) (q (ReplayFast.packedGroup 6 0x38e11a9107083e163c0f680e3036f43e415a40e3846a441c2c7857f002a106420f81ff03da1024377805b076e0e8c1b9911921b60a6c07189350ea60f7c0db810b217e24ea0dbc6af0ebe13b428481b70672078c4a18e2e81c7016c00a8235220e163c2bf86ef0832107c1db83730536436c88c815906b60e8c20480e3021642fc26682f31f1e405c7b291d12001038e1d186af0dde0d4c07196a10c564292071c1b7067238e41b780e2867340ac1768339007223aa1b9c6ef06e50ede1088373047d0e9606e913687470e8c13782751cbd0e8e72982871fe906de0db8e5286ef0ddc1b7836b1eb90dde7a18ffc86e7486c958433981ca09c418bc31d238e01da11ac0150d864b3200ac015046a1b448834299963633742bd8cc8823b2b7c2d08ac681a3047420b401581a2005414c8a3f220e22541018303066202ec318426d84da3a0a15ac85b02e50a6600a93b711e50346068836302ce19cc00a835d068a499405591a7040227242d48ac681a303444878299053756cc226429991f603462bb80150dde19cc068858f220e22541018303078e24b41ad843b0662030c08082a9015a119c1b987070e1e17c42d6886318420e6457b4291a226445420c4235802a28fa119d0651d06585c24196a1210106de8008471200504762b69329222e147200ac015012302444e7401586a60344154811d24ca43141b1835d068a19cc00a810d8812080c0b3819b02b215fc7cb8f771d063fb40db8281021a4104a1191cf20425454804410d882a469c8278497201100561b1813306ba0d1493282a9081202ac8d380150402082c22489cd05e622547d88ee31cde0edc4498f908157441c20b858f12c500561b1813306ba0d141a38339218a499415484090dde0d4c8d382010416176444a93b706ee05041db830310e64a2439980c301e6040421089451202119c056843d278623043ab88e90156231c23b874313865a4c80f90071f2a043400a420b8afe163c7418fbf1fda40244b186ab209e1d048a1861881c70e8c8e987c11c6a1ddc71f40ab846a0a4401e820b04661e2c0718743015601da148c29106de3cec23b8f3885230e8c8e987c51d8a1d1c26b42358f42253401e80e3046608d4148829b0532224c76540e38f1a1e2c3c2874301c6203a136c36521b60dec804827512e909764b18763082d047606882a90ce60ad4059c2030b1e15fc74181ed08120d4c1369041050e02cc017811d02ae05247bb91ff28de0e9208ec40906a60d940b794b528de25d2059d04101ca0a1c10181ed08120d4c15b82370166047480482ed062e1ecc3a287c3247e0e8c78c836f02b23dda08ed1152a2a26e412e872101aa560caa0811d153502ce072828708120d4c1b290f9074605643e187c71eee1ecc8b580b3062d09b6101858f0afe3a0c0ff81ed0812105413692b3209e40843908f9712720cc4180900904ea1e4a3c4c589137d10ae460878908e21d5a15ac7ef056a441c44a830310660cc408091a8856b1fbc0bb805b129605d40688673055210241a9857f1d060ad4a3791ff2042402413a91d306ca0dac9a4904e856b034415486730afe3a0c0bb817508120d4c11b842b082e41044b1828706ca56e41ee83e5056a25d2215c0d1055219cc2bf805b059640844f8842b20fa19dc84347ef8ce6163c8838895060624b402d843b0fdd1ca623280ac887720cc2c740d188760d8c862926501a205a403d9107112a1ca4b71930a92cf3ddc1d2d00906de25d2068c9e3087619cc932835d068a10241a98113137a520c4b3896301a215fc827825d1fda0e9480449bd8b1e441c8d382010bc32b2c2d489ca8877278c0898091087617848838895060624b402d867312721fbe11f83310066030c080844d08c202b22f0c41f081219cc048857f0b1e3a0c1a9937713c240241b2827512ea0b2cafa443b937a19cc21d911313c22254181892d00b624e411f83310066085c061960c8877044c377913121f205bc1a087ef0e1e04ac2f0923b262e27c444a89f302ea47a4012843b0c7127ce1a086ef02de1c3c87c815d0712494c8ff49f18afe163c8328e830906420483a89eb89da12d24f1c20300f527862c789630835273e1b1804f02ca566485949bda20e01ea4d6c43321860dca21dc3410dde10ec21990c28c5718ac219476382ea1d8ca41442b885611324afc287050209d47e3477f8efe17ac20f494d9f9a11dc7e7493b899a286a49cc2d9259924b61af837702d923ee9db844883c7396474286771cf1038e07181e2815b23ec056480f89ae203a487c05d00be0d8a475c03f1dc123a626b88c7918e123c23e8ee4918f1d5c23b8eea918339ec72d86771d11203e75f84771d791eb683a94208eff040493b4757a0f641bc33b901a8a3f1a7c28f411d823a421c82086b521011ca6883913112ce1b4685b80f906c604cc85946c185262cd233cc5a9148d199e4af85d5896a550420f456d81aa460a299ca4d0b52332225ec41f08364c2c18188c0893b27c42d48b90858b206441493ab2c7a0b121b0d3310fa61dfa0c0c6f50dee3182004c00903022f6a185c40b0d7506063948009093a06042c6830b17e2169c2d485bb24fe2f9c4fe94bb03ee04c425f81aa86171ca424e81810b1a453400482a90616231c48786d124fe12541908361097a16a450089cf06263b7c2999344897b) (q (ReplayFast.packedGroup 6 0x64e2208445193105ee2218445191d05be3488684829b00243b541438cf232ea09ac6a119d504764b08979132615e44c2410d910e10c4497891481cf1bec2a440d189464972048c06104ba1732003c091000d0296804826f2081002e81e826f200d001e00590fb000d005645785a71165002e003801511ba002c169800b000e00540fa8131067205b498a86730abe145421d401b826a08dc11c891e8017002c8a580068017001c97f80a501a2046c00a820b000e006c1a1835b0d46015c005856d2701002e30d800b03f1034600392ff014a0a6c1ad819322261ba406883b714320052068c67301590296a7c8007800e080c0528007002a16348fa40a5800e441c0038203002a001c05283270416106c191858d02ea223c8f340a5800e441c0528939000e441c10580d1082a001c00a858d0c6102961b1835d01ce4edc052841f03420b9c349810c814b039c9db8363218a0c9405280d1126a105420486730226112421082f30469039e0039107218a001c00a80d10606105419884bd02021712068c895000d028e26c841e800f0054003926502de028c11b80e727224f54068866e81cf001c93280a3046e286c34c801502de4e1c8a080d186821bbcad581428147005400392652282286c1bc8007068205bc93280150dde47fc11f86731426158c2da400794360de40738a1b000e121406892f104a6028c1b192e106be0df426680570915028e338811d00b61e6c051411d8ce2121400a835d068a0df4099873308b21754051c1e50145034650d8007090a039c00a845f023a4b841af86eb068e0df433980d10146157c2ac816d11fe166208ec01501ce117c08e805b0f3617541ad805b08ba1bbc2f18673047e085c0bd80a2823b005422e845a81a3199caa080d0800f039c50d801513d60bec003836306be444c8bd86e906fa133450c92f0800f286c07389eb05f6001c978811d22f6016c0a642fb80320214045814d8f36133208ed2f1218a0d74375946c800f039c50d80150dde1c3422f845d096a116c8bd805b06b6047491d8006823b0d6c02d86ef005e263a073c0e706f2286a073c2fb029a0054338849701ce017c11c80ad0536107c85d837e81cf0bec0738a1b25c2122c1af40e7892e0bec0a686711436039c08e844d0bc602b41bd8167083e0a6e0f184b4823b005438486e10226522c11286710812046c15b84a7269a1a9495a84db09ca52ac4288857109e206408e873f212e4e7445c88bd053513962c4970689b72b2c2d08ae2894f005425393bb0969129e08d917b0d32251cb1440e7892e0d6c17d812b1436005437780e7074714942b440e7996e149c9e396370746107c8bd80e70999125e17d8a1b218a0d8c1ae813309171a9435142fb8dde006401680bb019237344398bad05f619cc22680ac829b286c1bc80150e1a129c24b835f00b6122c10b82110299129e1ae84978ce63e02245c6ef06b620d2242cdcd10e61a649c343a3874615d222dc35d02661a8a21dc449015910861ae8201068a469a1dbc1e30236118a1d1c15d0ad50dfe1bf835f0dd61b948d2437f82b2059c2b9437d921e0df20f1c0d501860cc2084c1090ec9028e0f180a3092212142458e6a86f7585c83a942d0f590dde27284db1ce1078e05181e3090e11fc73f41e39cde123482f401586ee078c00a8363216e452a1bbc13100290dce0ea8528867304c465a425389da1752051c0a30672120412943399cfa122484041e3802a07d409881e285bf181c40896aa856b1d84398429b95d6214c577426d8d1e270212ec4a701ad082e6e68872828302ec0638330821b107c20c81a102820b7a071c0ad263e17c200ac091002902ce8458c9d199a317467c40ab9d0e09d48054015802a1bbc97980b324ca0054204835306ba0d8c8628345026619cc089810d0156469c100820b06e2225422489cd05e624d411a40b38ce602cc0718dcd002a4b8402d812b017a097485f897d0d1909760718dcd002a4b8402d812b017a19cc377897d25664c5c4b1858f266e112438d86930efe02b2071c0e30ce602ce08980b281c7107c0718673002a4d440bb805b1296044c12e829b047e00ac0db8691119214542bf825484bb4d4402d8693036d038e339858f03c6016c00a83710dde112407192a7047e1dfc0198728836f1a1c344808b0179038e0f1805b0bfe4b0c8ff862d178a12f2051d06520ba123c73640158122028c00a86ef036e04ac071835d218a09741ae8345036e04cc93290c5175a1ccc37286eb0dde0d4c086817f1f02116c46d96c10eb90976375841f0d8a490c22480ad217e363a11acfb11f223b8c4498e6e81c7038c0dbc1e303da080c2c781b683c724b420d40e38146005402d80e30406059c0ac857f27aa078c8ff838306ee170a0f1c0150146038c0b3820302b2016c1a993d521b610542bf840923fe4d344b382a900f5038e1ad812b00b6028c00a84090dde4adc20f841b0646038c0ba825d03c608d42bf91a90afe21fc447423586a605fc13641e386fe0dec31c80251359038e3778015083e163c05192b70d8a038c02d85f126420a6c05640e3802a028c95b841f0b1e038c02d86ef0d8a18e42f884f5047e00cc23040e380b647fa051c091002a1bbc071926506ba0d8c37586e5026608d4883841f083215fc2c781ff2d8205041d1862701463b1c4d985a514a9) (ReplayFast.packedGroup 6 0x4749bc405580220154037810b05a604fc9d9814f24ca051c8ff8629029215542dc410b80220f44037c05505a601bc00888d30682121438586ef029a046c22583752a4611842c78849047e0064099805101ae05dc07f810a828f0d04012888506bd01be0bf814d002201bc8988375044a051c26682a700f5051e1d8807a80df154402ac01106821bbc02a806f1322051c9c68842828f01540378011027e053c8a6825922620d0437781b700d208fc099805f029205b428b95410ce6051a0dbc6ef00220d0402a806f027e44c40a7914d04b2264496b8153019e02ec13995d50dde00441a08991027e096496b80cf017604ac0a990c3229a05a420086730a3a051e056855713c901be02a8011226205341ba806f21f208dc11c812b023a022406381b70d32286a037c14d00aa00440378259023647fc00c846880df19cc008805522620cbc1ba8341142601bc0ad934d10f501be0a6811b00220d04242870b069a063c02a86730c5a0e1486d9131065e0dd43778353028e01bc43d934d0cf617f20a3c01106ea163a08ec7db049d015600883d100221c2c1a086ef00aa19ac0a68841042201a49b787ed018e03540a387972c8e129c1bd4055802244c438583410dde0e141a6838907f20154099815d02b619ac331814d023a08dc17d837b085a51ec3cb869905290476008870b06820e240ac815b02ba0e141fc913106ca0d4c197934f269a0dd42668975208210447df406f810a220c08e806e854f0e848474295811206de04280bb08a10536932801080df410478c90211f2e0aec7774055a1f200460038010803713bc398401180220d0c6e686ef00360d740c4854d0786085414a86ed0fb6527448986830ac210e41ed401b80360024008805500f60fdc6e685bf0e620fd42879685106e17b202ac14d003700441a186ef00364b2c349818d241e015411c81b680ab0154971401b8dde483c50d8011054e16fc34793b30cd6006c4dc832f25c223149a6816502d201ba153c011003600bc47181b6850f17fc4e041b780225b240db40e38eaa32043aa832c819f04ac0998034814b1fd49ce401ba18a004680280cf014a0de40989275000e004427e801b262a055c013858f0e69004616e80110e0e02941bc82872cc64ee4004832f01c50a1e16e8009014a0de419780110e0e1bbc1ae86eb08b60acc071c57f0b1e19cc08983150651004605293b7014a033c098801103ea14a41b1401185ba02941bc8337044a038c004866307e2004422c82870b420a9a19bd4f9019d0b761b880a5a00a033c19b80a505a60e0400480b3019e04c437781f708b606ac16e835c803704c4afd801a8703033c19b92c3014b152405280092c650c5600490412042082c1c0831506590ca61978af5099a296c54e87b10a8d02962a480cf0dde4bcc2b183290afe19ac331832f115253e4a4580a48ac7163c2a4c0cf026207dc22d968503565ac41ae44c98b46168459143f1953a2c5461f8c3b07e230f219bc13103ea0d8c20f81ab00ae0cda1a4c3951831006e018801a81c719ac06781310dde1c6c0fb834903561324263875101c514a6afe927a8693454c92f409d8d321dd4997809d239a0f22196c311163d033e80280ce83f30e5c53e40cf800e033c38381f9065a5aac004801700f507e6294834903f1151e14990108a53005c0674349819e0ca69d985ff0ce60ca2067c0070692033c9db814c8a4f0984a4596b689cb29fc2d38a7c86934b0c067c007019d0cfe39683ed089623943f340cf867e033c0fc433f86e2286c067c8fd000e033a143cc77155e0cfc62c40cf89ca001c1af85bf050e033c2a38009119e05740b4850d02fe19bcb50844902f6265c7b3880b20b1033e1af80cf050f01bc1a493b8819f198c335832f0b7e05740b38169019e5a1406586a52d42002420087f1132e1e8cac282870f610fc6188869d0d7620f441f8829104609941f88bcc867f0cfc58f44e5921601ea008c01115f10cfe5ef8c7b18ca30b419f87030bf2563c32442a7854e2cea26ccae30b4a272a153c2a719e913363ea8ae315ae15e456544bd8b56312a153ccef054e339a008caf515e6296c54e87b1002112ae1f6818e87ef0fdc84a44a782ba0d7a194c7071e6e0ca431b44978b4231aa129c70104a5122e28784ce88b330c4661845918b1121638588d888b32cd465d8ccd19920c4c32181b2865b0cb422c425388aa094a22cc4590e59033e2df80cf0b321b8c9dc433986723412059c4490afe163c28a80b2887315340c483c308720a8c376445b8dca4ee20dcc5d303cd01564cf805503711166926872a88830064016844d2d0110ee633857d18b510ce37b86f519ad077e0ef910913610ec64768845147e1bd466942c589ee0b121a4c6e30691066e1d883c52121033e97c819b2c9e5a12065c5bf0196167c06789d48863168461944219852168461343c5851e05e41e244058b5a4ae21dec1ef01ad0ede2ff9337214218da1bfc3bd1cc21012059c0b302f641721bed6a10d910d6e01c82ac867330dc1498b3e85f710cc86196468537062412ec52b09561672129c5f90c4220843064135838616843cf8ced026a2622105ccc90d8230c20e1c20b2a5e32fa068c60503860342077c0ef1f5908d6b6e96de8417333ca858cca83f3002403d41938af632ea0bdc17b032632ea0f2c58d0329))))) (q (q (q (ReplayFast.packedGroup 6 0x124a16ec44508865704222844318850b1606a9502854b31bc2d08c56845f59fc62f80d6830b07dc9cf86910e3606140ef86db045d0a8622684012bf9065634884cf09a606540d5429b8486084c8ee420d894a1a44106411185360342013c0a10d22009c17b80eb262a069c15082a52a6a044419a84cf2786134a15cc69121464b52155c007015d06f609881f529f2077c98a927a815f196c00881bd055607f495b82bb05ba0ae4057832109ad0ae60fa80a1034e021c9c083ed213a107c1328774837b06f416e42098dc621320f3c69f25ee147c1628866837b004415581fd259214641e38577037a56c423a891709ad06f61558011037a082459741bd855606f40089177259207f4051837303cd06160c281290349079e98590a303aa079a05ec0bd03b50aae17d85a1063509962e8968c812324cc04880ea84771a54871422f93ae4cdc155803483bf04bcafe41cf8faa0e7c2c041cba3ee382a0dec0110b7e05220cac05d094611320a4d39907f9032e0fe80a1034e073c34c93990f22164c499919f060e122a057c0a10d32438c0fe81a7213a4e6405792c7039e032c3c8919e819707542038307266d027601995648123084c1e44011802212fc1544011812206544848055013a086c0658393072e169400840cb812206544848055013a032a07eca372761032e10d81bd0b4a23e204ec149012200240ca80cb12110246003809d01220e4c0ca80fd2c3e45344e240fd8b122e4204ec09d05725af4af995f901fa1b9486c87950476193a04ec09107262174209809107260fdc24982b90df205241eb87171a8e215c21e873f04ca1a640e5939503be1cb41e883ed045e02743b04265857202441c983f70926104c0a4887304c90f5e04883930df233545c642658bf61be438b8d4710a20b8c2b188290b7e0f5c10285010a5e2bfc1328b88882702441c98149057211d442e43f781220e4c42e82b90196052215cc0910726065424e423b8ba254f20dec9db0b4a2d3a048c5c3032a024411d81490636135c10185bf27361f74102850112023352048c149019602445ad41958292065415c8009168e4314970897d026602bc0de823e857306541d583f70826001c15c437184de4c0215cc40905760c6c19082fb0b0e0ae41b8849285733f2c42b873f10a220a43798cd30d3e4d1415c86b904f61e72190c71d04060c84491837187260dc218dc31b07265c3a209c149032a0824209839910f5104e0a481950b86082634882030e36106c36e820887ef052434a83790e36589420985a105f50dc6ab8849285c727b42d48b8c83cb16ec1fb4195828e001c0f28393073206542a882fa83cb001c2ab819585c605241b88195000e0e4c35282bb14c2124c0f289c513750656003837105c6052415d81950aaa27fc34c865486e3052497383710a92150c1c9856a8a8726747e5885112d6150c18d456ba5ce158c1e989c50809158e4ee85a916b915567e588510de627fc4b58cd30a8608b45a541958aee267435281948a8720642d489db0a86500a171c2e3028d12fe2a6814885c7052434a871d06f2155419394d5256e1c6c2b681c703fe1b74323862705c64ac4a4684bf1b1d15560a4837903e20bec2aa855785f61694aba89da8aab0e641c985518b4a26d2202c40510c5104e20981f085fb143434882fc8a931a642a4871a8a9b483c2a4c6db03b5104e28692b08477104c61041f18a1a07c49cf869510121b343ad849f0c3502be25280af04761b9c1044485890a0e5c3dd4485ac862f421e8cb53073229ba0dbc1b7090a0f422a3c9110a530e8446241f9928215f449e41b7a4ca12140db81f88023277c0088a1683f3121429481f9153d14a624285ab0fc1145e28b83931239145e5b3839716990b7e2ff82de89cb17e440d88232a9a4c1226bd5bb073e4922266d59124491216242839f1189129e1bd9106890b1214932895888b317e4a1842dd88b20b72242c0071205116ead094a888b30e7c1c984e48653169c53f42ddae1e169c16e8a648643124c4918329073256ea047c22d011e3b220a4c149120502461c98320805b00b404842238c06088a228c53d0d4d112e00c8874887f0c9c40040cd913a033221cc6d50fad091604486a9048910b6a53872a801b19cc00643bda73221341de43f987ba53521fbc58d27890fd6ab483f38b4e1b521f8caa9073e2db21edd08f073a16020c0c1810742228a0c0c8e7073e22b20aac6f70dea05540c041c38b12070a1e8c911073a25621d8d509220a51521c0c1f507010dee101814f06f616343fd8174870305dc4fd816c869b0d34454434b918a0e7c4ac42238696088a077c16901dd0dee101858d029e05c21a6c39f12550cde0fa91f4865b29ac2d08a668653124c4918b5a8637516c5a543158b062afa15dc76705750beea93962314d50b761cc8b4885772a241c98a7285672e342d08ba681c34dccb489667082d01fe070807e854f10fc26b4295961e0e744e24273839e035a0e2c17702e607140ab40f7a50603dc0b841f3959a2a8456281f326062b22127c2590446284ca79814b258108e602a8acd0afa2b620dbc399074226da0a6c68f06350526003893e828f1f842d4810bab860e841cc8bd280ab004487d805481c729542d08a5280df038c3d8405580221c2c02a8dcd07e6579486292e12bc6525c0c682110266) (ReplayFast.packedGroup 6 0x18600a800f006e01c403091070a324b241bd83030aee0f1c1f380b5224e16b443180b0816b040406b850b066102c60588b91173e29dc22286f70ef602d2058c39f0b922b3456c84450219018600a800f006e02c438981cf01ee07d42bb814f02e2048c19b871100c21de42d685cb01c60f1c39288672c3e0f342c540e3882e0774a8440b1806e03dc7e5885110321bcc007834d01c60cb44ab822918da02c430640e3806e3f2c42888190de6003c1cf80e3045a500c1e68cd30c1a14e42838ac681ef005403880f7073e04ae7688ae4823b08b416481bb0f521b4ca654115967a168459b410d8dee02d200ac015001e04341e7813e821b575c413801481ef59645d54015802a03dc08690fb022a2c3c09580370e2e214440c800f023a16a44e8844512e1047601b871710a220640078b170c9231b44b88c5307ae10f42ff8f491076047407a95dd25ad04ae45a8aa0822b04541d081298b120c5208ac0f721f60e8408680370e2e214440c801501fa003c08a82250236548c669860d0bee04741eb85a9139104767a4864d266d045687d80370e2e213c84b885110320d0402a86ef218a4b5c0a986a50256033c08a866f023a16a42ae89c6823b21940f9411586c21f4c12740fda1f621ec1d0871e81ef0054ae88295006e55a437b871710a2206407b855d07e103de37b956919aa001427c40b18a0e124a02dc4551fc500b630390bf029900561fa90fb0a8d003e007800700b6022401680150d324e7c2a24015801e016c02a880725b604349328225006e02c44988015074207e4669894e8163003c02d8055100e031c932936f29e659fa02dc00f0dde03dc9218007001e00dc87c9265046e02c4377805b025603dc953869921f6089408e80fc821b01541b940fd80aa16dc07e8cd307ae39d42d48a4a81fb01542db8239161e1e2414c81c303ce4e74205887881ef003c0038037001e43e49328237016243ec112805507ee003c37792f3006e003c87c9265046e02c409590fb044a016c08e80550b6e0fb438b8851103218441d780fd08861e62016c00f276e00b2058c12b00b60d043779141022a1eda016c00f21f6286a007c00f005a441c101841b064a0c7c1f380b101ee04340db9399015a0b6c167811f04460ef409787da821b441c18f8325213a08ba07bc00f005a080c20d83e7220e0c7c192809d25ca0b6416b8051015a0d2a058c00f005a0c849ea820308360fa41f39107061a00dc07b810d036e14649cc85770b1a1dd42db871710a2215c40c873f0b7a449c27b86bf01620ebca06410d81ee003c016820308360fa41f383c7220e0c7c01b869907aa18c41bd87750a1e15dc2db85f10e2e16b4279885110c6133c9058819059a10f49d5868905f503de007802d0406106c1f383e9078e441c18f832506424f54112809d25ca0b6416b8051021a02b638d86dd07790146287952309a500b6007832127aa03dc387831b03ea01449bd815507b2452c016869905ee077c98a87b502520964a6986ad09e212d2016c00f064203dc18d805102aa452c19281f526f6215405682db059e047c111812f005902b6190800f27aa03dc0aa851506361124028938122960f640fa937b10aa1c3c1f3877508be13c40be82e50ea202b20bec42f29a63fba0aac321006e073c2c7834d0d320fe2028c31b01ee003c190817d02aa014402d838082ab4b940aa824082fb003c07b831b013a0c840fa81cf02fa0c9411981df004a0902119c32127aa00dca3d851522d2163c12a417d801e452c18d41738ea242cc02984d282ab09643da413d85020a9a07bc00f01ee0c6c0fa937b22960c941d883e707a24eec1a640f78642003c9ea80370afe163c09e831b03ea01c40aa81730b6e1c5c19280b1069a215c427817d0bf20bdc98a8825212e200c0ad80f726f2080209ec58f0afe0c8401b809d2a460c6c09e90b7046505ce0aa830d006e003c03885b7039e1c5c42b873f0d7e13dc1a6869905ee01341ea93791116127c3ba415581d60d3209ed14b001d03de57d8ad515c211548cd85af0c4a0f1c2a98247224902c645d8af0801f0c8401b813d030202c40a795d70b1a55a42c484451c46419407b840100ba00cc22e800e81ef03dc0b940b1aba21bdc0aa80b105fa55a20aad5d10dee00dc2c1871710a21ffc1fa956919aa111429184f90a7616a405a822506ae009ca8f89de81630c8401b82dd0b1e02c484d413dabae209c0aa80372ba20fc42c195690e2e111409e43f187e20e741d08a6e87f3388c38d402d886a00b437843db87f6188a16ec3db064200dc2c7844905ba41921e8c0d70eea3d02190c32107a2053c2c683f900aa49948a092db027e01a40a881750406201a1fcc32107a2129c1e883212ad219bc33994d715fa1bcc17e43d18ce60b4c1e843f787da24543798cd311e50fb62948b0e87af31541d08ac68473015421d83a104710f4619083d1220e0c9c33943d18642574437b95690ce60bf666a84f905fa0f262d3843886430c84339888906420cd433743738de61bdc63383a115b10cd687c834106ba08dc377870f00b604ac3e986ec864319cc19a86970642575c19394d5130e0f9431186cc864319cc19a83f5064e0fe495b94d5130e0f940ff914b01ae06dc190866f0426594c217868a866b4e440c04321a56e07fc21f431b90f60e7c42e42fbaa92)) (q (ReplayFast.packedGroup 6 0x8f4006869517662cfc66c8aed0cde340c0bf822706fa016a038c00d0cda08f45d98b3f15da044c6818d091a0e089c3508ff080df16a450a40518b5627ba017c00d028500ae2d38c9a802b0054015800d01e100ae00a800d0b4200a6561839f170d009e3c783a1073e2daa00ccaeb073e2ec200ac015001a339a00ac5a1001a32ea009cfcb10ae1cfcaa186a1078e526c35e400d801a004c00a802b0032499411f9257276e257200ac013010e00549328151228100560098015066a00540438013001a014402a802f023643ec003870f06821bbc87c83cf08d215a43b58a1302ba052c0ac82170e1e0e140428213042a53c42c8850f0be50056009802905a600340098055004e43ec09485a9002900a60288027002643ec02a86ef001a046c03880cf042e01bc01492430ed501be0ed876a8053198c335806f065e00a2043c01321f60772042c2c5080501c687c801280a34994009402989364122013c007002700340138087003200a404288cd120e4b94115839b12aa01449cc8203113604dc0094051801a009c48388cd0736255404380c9018e031402881f50c7658ca028c9930b4a226a013c07106ea00340288bc700e2043407181f7171e049c0b78b8f088a29d432f8bc318160f24050813f107a206430893ab044a009c249413f8d761afc34f84f7032a124a093c051001a043403880e3171e11140fb819114ea197c5e385d906ca10248bb92c9256e0e9c1bd83c70ce62f0c3e18b9d0f061bf40f081531b4a4a9c249410d801a014453a865f178e01c411e8b030452038c0fb812716e60c3c0868b8f088a18442d3881916fe1a54ad884c1027e14342e08b9d0e6e148c0a6412780e207dc0c8800d14ea2c0c114823d0cbe17641b2840922ee4b24aef83a710da0c341f28b610f86026c0d98783092607846cb92f2821b0cbc05a40e3801a01444f785a9171d014602880e3001a54dc1e4807110d2044a071c07101c60144006810d2a6e049c0b7c3c90d2e07dc050850d03be251c3d74127801a0144a9b83c900e2014457e80e303ee0034086953702de130409f881f2b621a5428693c90aee148c2e08737029a0f3429c8126829b07dcad885c10b7a1bf42d6881f0aee143434a88050a9e04e41c186cd0602478c07c863d0916440422594c4821b014400695370792003402880e300e20434a9b956b15fa1a640508827030a4f2427c86fd0a4617ec1778c750dae13dc1aa8f4481c7003402880e30eb10436290823d065e01bc05a40e38b5254da05ac11303850146038800d040602d495b9107063e0c9402881130ce6038c08682d90159038e1158acb0b4e06ec55e405180e2080c05a841b07ce0034883831f04064adc089867301c6043404e917b05b201443b5410d9b76426c0e740e38456178205ac071040610242ec800d047a14840719177259221b418180b50be2026c2de865281370644089867303c60cc47cd81cf22aa036404d81e1095e39247648781007237c2071c071001a038c0f8876a81c7044c03884a7001a1484038823d0406577c33981cf01c61c3c42a810d05623f540a6820a8303230c4c3410d8a4219cc1db81ce81c7043407185a90302272a0e7c17b08923f82038c00d00e2197c26d40e18cb233e2038c07101c105be52d839b163d01c6038800d03ba452c436861b2c661a548518509093e4eec2ce84cb099e163c942956680e300340a7807101c343ac00680e080e307740fa95df00e207740fa800d2c66136c05093150456048c0b785a1186a1e9427d87bf0bf620740e78cf482df30c40b784fb0f7e17ec40e8cc9039f184421e8f48830329440c08a4880e300340a7800d047a148403881ce81c357842d094a480e30774006807103ea14840f981552bd2136c1d4831101c21aec41e87a7079a1c9c16440e1ac661a7c4f4869103b6129437386db0dc2038434441f3801a079e59d85a116690776006807a824b049456541cf865e01bc0e1c6731fb106ee84e83bc830b0284013921f1e91060632c86fb0d42139441f86bb04f60dc20bec49718a505c60b8895f05d639120b8c27b04d20a04726416f971e0d64618415599fa168466840d181a21a44252809f02de3d2426786e704760a8485d92c682a71a7c39186571641053e4778ba8821b198c6688cc3199a1a84086414d8b52281c4ec89ef14a228e419e822d0dfa1ee40028532821b330c5c78b35021a32a209fc185165d00563318a49149e294450a8015147104a63318c5919a2330c66680151951049e40c87ff0c220d5c29d40e38cc6038c68a8d0d292a30fc2fc86fb067a13ec298860a823b13fcb25410d845a094a00ac459104a208c435883f002903f602b807481c7111466640b1a17e16c426840158d420c2c1dd400f899225cc598400d802a031c05d808500320224015800f006e08fc05892650302038c9cc81b7273e0cc400640b1801e005400c802b047e499418d801511aa02c2071c89f073e2342058c01501fa0602030c0b51926218a00ac015000e038c4138061138a0e7c0944061802a018407182032bbe003c11e81b70d4a1ff441384af0bb2102401b80b11f9604340f88851061a19cc093839f023a464a093cfcb10ae1cfc17186bf268a13dc1068492823b047411683cd024e3e6a086c203006e47844c383c707ca143c888886281ef186c36640e38636) (q (ReplayFast.packedGroup 6 0x34602d807102961a8400280d1072a22da02dc00d01d658e41d0805a81d7003403689a681c333c42d08cc481a301b40be40bd80da3032038c06d130222a403d8071125643ec1ca892480e301b46a1898080db0454006806d0556034405e807b001e0adc0b7819512f6260c00282a900e202e43e4884f046a3f2a068c06d00aa02ba05ec06d001a0aac068897b072603ac05e8055030902f603682ab12f601ec00782b702de21cc4c180bd01c103ae036800d055625ec1c98379065902f603d800f056e05bc05e40e180f6003c15b816f032a0f4c03688f70296219c03887cb01710346036800d07320aac4bd40bd826a060406880bc815f0034057845a80db01b4003814e80db01b4ac54071990a338a036c06d0e3601ec00782b72c6605bc1d6810513d203840758071078e04840aa83d3001a016a090c6d90e590416070807b001e0adc036963302de0d4c252818101a20a6c082888301790416007822d020a36ec38d4105ac6604140ed40e180f601b400782b72c6605bc1d6822d06a608ec070864101d6076c4f440eb867a08b49ce82930366205c18687c92d761062070d6330476076c03d96330e36003c15b816f075a27a414986cb2cd208f46d44091952a1684548406d80da58cc34a80e080e317ec149833d045a489412887cd0f9e1ef440d87ab06b2183c16085390d663332036c00f045a0adc03d963302de1a441d689e9273a0a4c0d98817061a1f24266404d801a02ba007c00d029a05442a4814d02a21a64007807b009a426c9ca86dd0db209940dc95f30eea0242026c00f009a260c1558154809b054400781870556016c37f89e900e20eb41e9806d0c8201340bc91950fa221bc97b93d5075101c603d8189009901b603d814d02a201b400782ab00b646540bc804c80db17ec3e687cf103620b433f939c809b016c47a807b029a0544050800f1026075c0d481e90246064c02680d5063e4724499829d01d61284147829f044a01b41d6814f00e25ab2026c1210c6601320c3c18712f506562188c2e83270534a868150830f003c03d814d2b1606f41f74185974216845c34151801e079c00682ab166505360078115801a24944548391000e24aa007c00d001e260408a9632801f054400785a1001a2fdc0a695e082a3003c2d0810b801a042a007c00f0d320034966821a829b0e5426d40e19982136c2d080e0822b0e5c492400f9632003c0f38055073a255a007c1e7001e04540a685ad02a20d9495c8008829b079c379807b001e05bc0a68b1907961c9443387cb001a23c40cd80088303061c29692d282df0ae419d4151801a23c20a6cb110b422c4a0a5c6ff07a61c8c43387cb2d5a0f148ca407b908a0034008807a8057003438a402595e600940a68c7a804b009452485a9198500960a5815100560094579402b8056330a0a8ccef0b42330a064c6ff0191053600683488297001c5dd4025872200340124149801a1f8a00ac3430029050e00695be808300e40208e32827f0e7c5a6413787220e645ce412995ae0e4c5344127801a145c5ce962f1801046ea9f8092821b0a2412f40f7847a36ec078c0f11a01023e11e89cb15da296c53a808f157903c60788ae70a422c0a078caed15ce2cfa073c0110a425bf2071c1d50c8d032605c83d3296103165bf839117d502de0068b46816b003462440ad84ee0a3472740a5a42642dc366409f85da099ca19409b899e132c04f844c810f0034042c2ab001100a600692f4804b00a406580248053304c0148c250b7e0092014c92917ee00a4611869521461684604884d03de143407b40298a9a2c345978029179901862d48bf680b730242d08bf6805b00b45f54029983e1a7c1498c130052195c052402f8e361b7c1e1402d8b4e2fda014c229151500965fb81fd224e4ae4ad884f7183e05246118c251826195c222840e802b0dfc18192b2802759d41df400d801a004c00a88bf12920e844cd4015802600949cc800d00290096009800d131a16844b44015911a16a44b44013802643ec00a800d10e200bc1d08846802b001c009c013001a009a009c00d0026005410192b70032524402d95df094e021420d83c7220e0c9418f80610ce6044c01680290d261a6416d82cf0c62112445894e1034e16f41de812f02d2449c29585950fb613dc852842b004a039c67f4029a56e044c006802908360f9c1e38325063e02b404385ad2b6a5a2a043c8630cf1006600c8d06810b02dc66c4027804e1c12038d0f106b1018620d841f07ce1dd202dc8a11a1100a60148cba805b1b3c0c94013801a004c013802c802700542538015005a00dc00680132922228402d851922ee4b24436857706460f1c030405b847a07c40db4013805a00dc00a800d0302004c28c9177259252442bb83c707ca01844504013801a00b400c86730302005410195df047a00dc0db80290d9e004c38788550a1e17c42d687fd047a06dc45090990b520edc5224013801a00a401b84332576213c84b87fd1142096c0099673198d00b600a8071094e016c387801500e208f40068bb3167e2bb411382032bbe30dc042802d1a0a0ce4017917725920c341e3884a810b00341018aed167e089c20485d90ce6341c0c08855062202d465d809b0cf1016e038949100b501c6006870480b708f4006805b17662cfc576866f02fe089c0e7405b80e2) (ReplayFast.packedGroup 6 0xe640068bb3000a027411e92b7064e0a445c795230e72052a002c02d0732039c483808900a2181c00284a900c216ac4f781f500f2194a028c0e7005a0e640448b0301e22f1c5d9809b0c82124c9ce88170f9202e45b0802900c2110c02891070d861124a604051805a0e640738051178d022600694d5064e1a5c12680890ea205c2028c0e7092600b41cc8bb3013619040788b03273a205c3e480b916c200a419d805100c1026e01680e70732003404d80b5120e2ecc9ea823d01e22c0c16f84930cbe4e7440b87c9019a2f1c05c8b610052073a066c707067d026e01680e7072a003406695150aca098c130948b291e01f406380c101aa007410e934311b642cca67809a80470804b4f802d082a057c08682830045033601680e707320e545b993d5047a03c401284b9112100b6016800d031900b6007800d06a6001c0168009028e04c4a7c92ff03ee0d1c1a281ab11ae1d440a680cc828f001c0a340e7873e039a0c6c0af16b2039e073800f001a0e445fb800d0722063400683910a3223748bb92c90aee2fdc18183c7002e05e40c98c230656205460983bd0dba176a0c9c00d002e30942d38beb0a9a307c609844502a5063e2c6800e831b16a4501413fa69a04dc883841f03ea136209bc007015d04960928a7480c300340304129827e04dc094413f801a04fc540418b883202d20c3c027088a050a065c4ef04e5020e2ff9336805f00340658083005e0e8445340cb805e0e5c041c083001a00bc155891b005e0e6445e4083805e00344868399115501f600b800e805f01f44a9802f119502060d087e880fb25dc03e85a9113101f603e800f0102268c95386dd12ee169c4ad80cb258d0206003890500fa4e041e3800f010602044cc92af105e1f441d9893707c60f841ee83df135e249c37f867d1352507c34b83270dbe0b1c366407d9196003c8bb899911be08a403e8081061a0b0c3d4881b131625da0c2cd691ac61ad46b7418386ce270a0c0c695233905f68de82e6813f039417690d5013d05e6873845119bd05be108880c82ab12ec34241518aca523c20c4087810e1b3a0a6c35f02da0d1c93e414b888a052c72e82751fe5052e1378498827f003409f8c00823b195c221811c805f0e6c0174147801a051a088c00d090902de37b8cd480f703fc03d40af815e02da07ec00d1211039e0069618809b01345e140e1801a5892062c07d0749030e00694e4817f2be405f8aad001a423205fc00702222be2056c0ad1cce09d47ff4095a2d2431200bc055002e02d2047ce0f003711c470240178406006c05f85bf27525a1404a80170e6216cc1f582050a26040407d80f5000e198c3348263047a06dc4b2808e812b16fc3989685003602fc3f585b2803716fc9d4857101aa030c06982032d0a13ac00d80952d1502fe2df857101c203140738597017e13ac28240bf818a4e6c28d80bf0b0a4a9a062c0e10b7e4ea42b8939b224e060c06283eb0fb208244a840bf8b7e15c407080e70b2e12b4018818f017e0ad2073c6e30a5a12ac39740e18b7e10b2062d19f00361dd2044d515222a0b82030c0c5157900be1ca802c8053052c0148695005e062415c80e0805f00a434a92cd02960184252802e80c300a434a814b00c202242c980e18e361b7c86e4089829600a434a92cd005f038434a802f2a46132a030c695259a0da4044402f8d2a548c07e84d0805300a40e0802f02961a5403084cf2c422d043ad4089a146165a017c0290d2a4b341b48593005d00a604484a50d2a039c96680292be202d2014c69501121294073871b2a02127c36f8ed9077e191c404802881cf164c38d86ef06d1022634a871b0112052c34a86dd0dde1b640c5859d1226165c0c683b9029a133c268850d0a1214443118d9f0c2a193c29a86cb2cde14f436d86d90dbe1bbc3379577245a15641c680e71abe25fc6db40e781e2039c22d414d8dba16741dc8913031602240a6850d0a121444327815111b6081a0a8c41d029f1bbc05a414d8dba244c0a586952c421d6a0a5c6950e36010c09ac6950d9a0186286800e805b00345ac8061161a0034377871b0d3200b2030c2b7001a003c0308a03025704c4a7c81f711ae49ea030c00d00c1037e00691a72d461062038c1a7052e03d40384095812a1b8c1de40dd81ba037c7d44121853e0f7c1e0411587961012088c00d057501365d8804d020b003426a410391a61a5436683db27a50386019801f048503461188014819f444cb5b91a6817b0ffc88a90c48137026c05e8e8904fa3fc205ec28b04fe392a04dd0491cc60a147ed4091819e0d7a03dc5e92b2901c6263810325d501b615f82a680b735b438d400f80b6003c1ca8070801f003c02d836500da0024af0407180b60d94036800f0012136a007c07b00da01c43488091001e0adc0b78221259a016c04d82b3071e0a9204dc07b00e21a4400782b702de4b3400284a50222016c05e838f12de06144b6819b0c86026c3e784f70bbd02f603680710d224b3402d80bd07265782048c071001e0adc03d816f00e2016c04880d101d6260a068c1950123016c038806d001e12940688607012203ac49080e103361f3440d8649025503ae252869107a64ae434485ad051e43cc8d896ac81a3016c036809101a20a941ca88968123016c0368421072a0242068c05b00da034449083950255)))) (q (q (ReplayFast.packedGroup 6 0x383c70584af0ce6163c35780430bb208f47088db10016137401e807e818301cc00a86ef08ee11f42388e1d1bfe19cc2248043095e08f4005813d1b6901ceb7b800500e600540478449095e03044f384c5054e3552060c449095e0054247847d1c1213141538d4a811f01cc060808e802b1bbc15b823d0029034624884871c09031e01f803d1b5d0306060943f1a590306237847d1a55006e02c84ca802b005415b801b018203e49428751018a35246a7817b08fe06dc0778d5081830adc00a801b00161bbc054c0ab1a41002e00580ad0e32029c6a784770906352c6a480b10891029e33986ef018e1bbc23b8483091a029c0558db0814f03cc0568719217e01642658e01014e02a42c7801f245614da005c00b1c3a35543a889e71a6e02e602c809a80171bbc08980e700160aa40788d411b6a1d44922401b802a0adc05686ef2dee02e400d80d10226002c15489d301e251a442c80c081a30adcb7b80f680375bdc05696a102fe383c6aa8751231e006c69b40b9adee1bbc05c81012dee02b436d86d913a618dc85f821926a5005615b86ef011a035400a96f701b2274c05cc17f0171005606a82b7015a040c339866f002a0adc65080ad0dde03440788db7016a23242bf40158b1e02b436d86d90dde003405a951529da2254195801523da0912081c2b701aa039c07bc6ef017302bc05c40e78db61b64320811302fe229486f863681bb12242408d3081b30bfc65080ad0e3202c485290bf10725a84019964f0c0e0aba06ac08d015a1c6406a844901620364073847d250a0372073c0ad0e32023406a84490162036494280dd08ee039c15e8dbb2dee36d2073cddb2dee375a06ecd25057a348206ac08d015a1c6406a80e70162036423780dc81cf03440bd40dd81aa023438c80dd09a6039c15e96f71bb5039eb7b8dba81bb11b423882b702f606dc06e82bd1b6e03bc69040dd9bb203bc69240d99b620af46ea40d59b5e0af46e940d18dde02ba066c6ef0199033e1b68bde819b43ac37781270b5e2bf2056c14f194202b2063c0af01e236d2062c71902e5030669084891b5d02f637794f4817732e42e340b98dde03da056c00f0b1a2322055c0af01e1026e2418e04812b01743cd40919a4634b430f8d3881130d3c0e44083800a2bb203cc72d10121d82016c1bf005901be363810280cf00145694061800a2a82028c19d249d00be0178278809f00bc4d24045805e512a020c02f0e7900b60179156804700bc42f40158bfe09b2005d6ab02fd001600a8007002a002c0068527009e031c12b80050dd218040484005805a0e6403e839519061bfc006800b2a2a005405e80050a4e008c02093372d9601446258a150b4604ac6384041844a4acc0a28c83190231f463b86592cad008e016839900fa0e5402780050016030400680152a2a02f4959802306c653e40998a1500a201140204051a66e12f2027c0150016003443b96c4808332046418145185a2c7c80a8c7c80470054005800d019d005600a800d001605440738005009a00b4073807d07322f1c3328015005a039c006800b2a2a0e640078b8f03ca04a42d3852300c2020c2498bb30dfe11140c18152802b00b40738399072a2dca005c00b000a19ca005c005005a005413b826f04d20dac011804f001602b485b90288017001400a827704d200b41b58023009e0dbc1378041269a3d540ad800b02323e32005c01504ee00b4020800504d20dac011804f269a45a4020801504ee4d3407d800b017609bc016836f1eaa07446f5800504d20dac011804f04960e64006934902c6410401284730e1a187481a93bf0bf90106002801504ee09a4016836b0046013c1b7824b04ea0e6400683031186078c0a083330662455406c80f3020234dc71e8e310082043c92080250e1a18741d14041802a09d413b8e43005a0e540738e33008206640288e41035e0422028c01504ee09d473f8e43005a0dbc71e824900ce0e540069323022e49f40bb80ab0346157c0da83770189013eb4f82011fbe0c0c8854023805a00541b7836b04d209dc002839901ce008cb4f82011fbe3cf4181815f02b603e47cd8363009e1d4477f8ec905ca066408f89ee809f3bfc7cd86611d9206640d589ee80470adc016801506de0dac137827701ce003401182cb05a24d348148f551db6057c0ad80dd1e16065c7c5841f2639008e01180b5004600b400a836f04de09dc0068055009e01443b7934d02b63d52027c055005a00541b58277000a0e6408680ad02b60d7c3749053070e1d7424d4023805a00541b7827504de09dc0118f55216e38f2011c02322e64d32011c2d9002a09d413b90b71a6e1c6a00ac02300e60a347e8934d1b96494c01180731fa208f4003802300e64d347e8802d07320e54073800d00de008c0398fd1269a001419782cb005a0e641ca80e7001a01f40568b73002a0512011c023016a015401180791cae00b41cc800d009e056c97083ff028a3ffa027c055004601e472b802d001a04341ff882b0129008e00380791cae008c0ff9598804701e472b87511d9a00b4073839922d242cc011804f1f3e06ac780819913dd01e6002802d073250ea037c05116e500160028007000a0b4c0168399072a3164007802d072a0e64002812b00dd014602a83ff10560342002c07d005a039c1cc839516e6026c337802d01ce) (q (ReplayFast.packedGroup 6 0x36ca047c4df084e19d43f987e508ae184c3374077895e006c00086dd1c32379c25d84c501ca38546a880390052363c33a8191023500ee0e5848708f637ea005c28b04fa023c3178dba8007000c000800b220e00dc20f81f502c200ae00286ef015e272cb0781251ad5002e3778143003602ac04a8003001600ac224803b02c20564027ce011aca011e2bd897e807700046ef8e030dde366c0da8411007635940ae85ef0186380201dc6ef004e0014006803b23160644023402b8156006c377850d0055002e00a803f001a4e2c00286af0002102420f81ff02c2002c01682e905e2480448c93131c49002e00084871bcd000e04a80ab00361abc00086d90dba02c429e856f289e13b40058003007e001489080150812106420f81ff03da00f40b380d705d20c240168d7b1b7e358c6e781bf2cbe1dc4418402d81ca0c5a001c01b0156025436c86dd016215bca27800b0a7a000401680031bbd00b603b8448800703940028d7f037e381c17884e9005a000c027407781561b7425d8596801713b40008de9000a002c25780771c06016421495231aa601b46dc40778dde00140008de901ca1abc01f80770e921cec71482f1063a10240c3400b80021124206800b1c0502c604a80ab003602c405b8e21017238342c784710a1a112470140b9801a0004276946908ce163c85f8e030c0e1434883800902f502de0588095015611ec7069469090e380a058c095015602c405b80b908f6360205cd469090e35fa05bc0b10156006c05b8d8481630254055801b00021c640df80b10a82152c05b8de71c16473c6e491ab0d9502de2c780010dde143488384390b4e050a058c6ef0251025636c86ef0dba34d40588d1b012a34cc2b785410afe17bc1018126812b02ac04a801b0002163c28685eb089234ac005c41f001502560588d350156513c2c684ed0a7a346c0df86ef2242025468f816707163464257965f0eda1dcc3a69129016e34ac0c380ff000a000420c81ed007a035c692830924b2348a05bc0011a4e016421495231a2e4a6c69040958002349c37781d90822107c0b68061004e111404a8d2a816334d437780b11a6602dc29e897f1a3200dc0ac8d1f0bde177487540b7815602c40068d350db202dc68c810f248200dc9a48dd10e5e033205bc0b11a660034091897f038a14fc01890a51a5902c600680010dde05740b08d19083e297c013818f26460694023c011008d02b66fd8dff08ee34aa055c097003502a602f8d68812f000443e405f92fe14f42bf40378002056420f401b8002001405f801b28fa00be3398dea8037001405f801b005e00dc02f947d0ce6387202fc673134100de00280bf0036017a017c037011e02fc00d802f00bf34c435b80b0805f00dc04780bf003651f402f86731c3a02e4017408f811e025c69082711b4d025e13e84b2811f00046938dab04d636fa01bc0010e321bbc01b866b0cc64de403f8dbb05c202aa03fc0010e321bbc108807e80e701cc189810480e71bbc04b8c7680bf006c33989e6806f01cc02f8037003618bc70e8e2b0d6a001405f405f806e006c0008deb1bca349c31784771bc100de00d8001006e349c2478de4806f006c01b86b30d6e387a01bc03700360a2c06e847d091e38246ff879b0892016402f8e1f095e353c0478db4814f34e4690808f85e21d2a01bc01b1a621adc00087190dde02fc13f8d2104221da40b7823d00be134c68b88811a56545425b80370ff1006e089801a807b03fc328402f9b76000438c86ef05ce02aa00dc01b005e19cc01e40638612348a01ecd371b76388c02e80a6805f02b400d80010e3202a405880630ce637ac6dd8da504fa039401e80b7011e381417982f5005e1104a31861309da00046f587410e86450c3a696e72536372c6aa830901ea5bcc71580d71c2e0bc40d692a4805f13b40008deb08ce4c8423192f10abe389c0198e170f0e5914270802f1b9502de0008deb04fa112426284af00da3552054c161015102c63398d36815b0004377818a815303fc85d85eb0a3a163c276944e814f0004243847b1bf6378422484c504fa12bc0368d4a813b000469384871bbd0176276871901a248dc3cd853d00ba25fc02d409b8002039406d8d44812f08b45b9404b818e34ac0258d2080ff220411e40738ce6274a021c05f00021c64377823d013a4a5c22784c502f9006e3778001001a02d41488673027d0056377818680171bbc0138143088e10e2000c00b015a1bbc000866f02fe34dc71580f92166007400f945508ca372c707861f015e0092000c001001602b436c87190dde5bdc3398043047a005414380a90dde08f407c92850ea2031403f4015800219cc0218015001a192a00ac6ef047a002c0544001801602b436d86d90e321bbc31b89d3217e1a140008d3702260aa4021823d01e23482000c0f92166007c000400b80e602b436d86d900165bdc85296a1006618dc00691a6801702b403990bf0e32002c00d80b08017002c05380150892025c089804321d9025e04d8e1c8017029c0568073217e12bc224800b0086044c70b8e1d09623812005c4af08921bbc11e800b011a025a053c0ad00e642fc38c86ef0ce619bc0218607047a029c058844900ff01fc04bc0ab012d01fe00a80ad16462cb45948b2b016e2c92039c015015a1bbc03980c11c1250a4247848d0892) (ReplayFast.packedGroup 6 0x87c016c2b90871002e1a9800d005a050c0418017028a00bc2c68179088a0f241a98afd001a002c2a6810502a653ea017c00d005a0ffc0fb85f50bde0044006802d0b76050c093857b088a130c825402d83ee00b400b80a2805b4b2406981d5039a004403891268003000421b402b8002166a014c0010bb5008e000856080370004a0f401180021c6a004c01b001200440118137000a0e5c19481108023003c008802789fa04aa004c023003604dc03e865b0022002408580fd073a0e5c2c483f3057204545a240238036003c00b865b002204dc00480610b12001407e85a702220ae453c8404803704dc0a4401980024a9a00ac69f0925002e00092428007426c000c0190006000438c800b0d9a005401680530f3619cc4e986631c1e11cc70e4015801600642bb8003000211fc00a841f23520594054400b801a00642bb80030dde03ec013800b09da00ac061803b002a050c2c480470af600a40118d65024e366c0ad80bb082235fc00d80d717be0dbc1848dc28057000c00c85770002107c0fa910702ca00aa013c0190aee000c00086d90dba009c0168015083e441cb744027800603ec90a8449003200040188027001e37840c08479005d00c600c80011b6211e46dd81350ce500b600086ef005a441c05a402d8032000c00086ef00be030c4d58d64804f003400180010e321bbc0298449089a4cf44eb82e7001e441c0c0800900e602f200cc003005a058c00087190032000c366802d02b6484c36d86ef1bce36dc6b5800d06ae057c6d0841f082200540138b731c0202140aa8448803319cc016800302c6000c00086db0db21bbc71280191bcd00b600180010db61b64377802d1c4a379c01880370033388c33186b30c6a18dc00580691c0236dc3048018806300040018719006500b6016800300021c6401880370d9600e44e980010e321b2c00186631c56361c6f58e1d1c1e0bc426e80650d6a03b42358e05089205ac25781691b4a016c0d8810700821f7c022403981f6179485c40378006000438c867300671b3405280fb006d00c6016800300021b6c36c86df0e321bbc01c921926425b0c2ac85e50d0a132c91586cd0066441c01d803101d20e24004817b1bfe381c35a8104806300b400186d910c201a43a88030805b000c01680fb242600da01dc001002a377a01bc0030ea242cc941801d00631c6400082e70dde003400280af016a03845458aed01e2037c035402d8006000438c86ef0d9a00b4018853d02d605a420f865d030a0412016c02d0db21b742b78e0b217e165a016c453289e00b44e980371c4a36147108e230a96185c033403788a6513c018c0030276163a016c0010c8900a6001816b02ca013a011c71908824dfc6e085e6803700340008ddf1b3635fc6f78411019d002eb6d80038006006c35786ef0016008c2438491005213d404b802d00ba074c2b3922d245e238423091ab013a181c0198031003e370c94b808702ae09c46d78a7515da0d94116809e8053003c005802308f6121c246801b00521434704402d801e002c2bb80030036025c2f481748047002c00d86ef0156008c68d802d0a1a017c68c8037018500b60118d1b0016000c00d84491a5611b40bd8d2d245e23842b38607010d008e0558139001615dc0ba800d0006000438c86ef0bd201ec2bf80c31fd6110448c841906de018a005c0030002002c699803b1a5a008c695846b084634c427785e50b1e156c8908d1b000a005420f841902ce18cc01e8d190612349402481071a4602441074023805a0014011402d8892000400d8719098a1b32011c449095e002c377921f1a2e0004693801b0d5e029a005c0030002008c27a802d0076379c700844900b210a485684af1aa2548c005806d1b6d00ee001801b00021c6401c85e50d9900b60118003000202ac0168de70ab217942c7402d804602ac244800300360394016850d0072388c71282f10076159c6c2803f25e2164c3178d93240e372201fc003004602ac00d802d0a1a00e42448e230076159c6c2853d1c4a0bc428884af01ca3854212866f09c6000c27a801b0d5e184c31787f71b9219dc17c8dd901c637d201dc01b0006143438c844109ea1b6436e90bf0bae01e403796fe807315642c7402d80fa00fc001802300361abc03d80391b4200b4712403989ea1b74b6185590bca175a011c00300361abc00080230052120c01f84711c12378403d8d9d1c2200b617882ac8053112401d800300361abc00080ad1bbe01ec2f295951b3603d47038d4905e20d6a011c029004600042388de10036384417886af000a00042388de1007e00b42048014804700ec38c84410006006c00080ad1bbe37ec2f2851101ca163c703853d0ab60bc42738d7f17d23644065802304fa09c46d78dc3060a01fa011cd7f0002377c00d8e0705e212bc00186af0072012c6d7802d00461d2c2048d9b00a2352201cc0011bbe006c70382f101ca000c35786ef0072352402b8043056e028418c94cd0f6635943a2945e8087015c03a93cb033d00e638c808d0b261342014c4af00021bbc0148de1015613146a58039054e0adc15f85031b6100e60008de104fa010c6d84029803600040c080ab0e32006c00086cb240611dc03b801b0052131404d84bb0b1e14f490184af00021b746c78191011e378c6a6803901261d3c3a28d790086))) (q (ReplayFast.packedGroup 4 0xa7caff800103120efc37585990ba2174c06b80990d62069a000c189000207dc0d3800100320d0c009401980020f0c168835d0027002402340018046006c0c480010242075c01f804a80030624010801100020f041df829f05aa1bac0d3859d0b3213cc35840018032062401e83c700920a8c16a83b5034e06a400981c70002528c2ce91c90a5614b402740018056125491c80250e1e0004b1884ad194a013e09790c280930f1c015818907861bac37286e90b3a166424a958d009e48e4184863f004900fe29280490b3100f601f85a3007900fe011803e809f0f0c1e081d5263101262e785cb0ef901160048038802b00540224047800601242d38040808b00ac022803b019200340214039800a011c2d4802e8017001401c40098012002a026c00901050096004802480970024059404980122dfa023c009139501160048b60808700245ac404180122e3a01fc009193d00f60048cfc807700245e3403980122a7201bc009157900ce0048b028063002453a402f80122b2a016c009165e020a015c009000a2bd200ac009178e00540264009801a0022005c0050016000c95440298b4e03ac21c400b80160d4c041802f0aee087c014802d010600148bb802b061a148455e811d017d00b60a185a7005900be1a9851902864d2c093857b0b4e) (q (ReplayFast.packedGroup 3 0x4005400380220014001802e80230044013800e80230eac00880410086003c00b8047007600cc01480148023003c0088045000a00c2009c045001d004616980390256003a001c5a7006d00060078011000600040c4801104ba02240099063077e0f0c1838681294616742de852d132a04bc01a40138312022412e86eb06860d442ce808b006a0a5c0fe80b480030134000821f0aee0624008869b00261bac2cc859d2c62007cb15808126f9004e0c49063077e0f0cad38307003a58ac04081a703d607ec16385bd0bd9000e000869100590006001800100aa011c004800100260f8c02a80470872168c87a4013825a) (ReplayFast.packedGroup 0 0xa000400980308003001c01c800d0002002400740018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35784 : (runProg 6 (evenMask 217) (s35784,get4 s35784 0) p35784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h84 h94 h100 h106 h109 h114 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7608,(R u1 Z4 1)⟩,⟨(R u76 Z802 76),Z4963,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1602,(R Z5479 u124 124),Z1602,Z1602⟩,⟨(R u121 Z2547 121),Z6614,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4082 u106 106),Z7844,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z984 28),(R Z5093 u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1830 36),(R Z5650 u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2755,Z6878,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z370 71),Z4304,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z5201,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,(R Z5854 u114 114),Z2044,Z2044⟩,⟨(R u57 Z3032 57),Z7105,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z628,Z4596,Z628,Z628⟩,⟨Z1387,Z5372,Z1387,Z1387⟩,⟨Z2248,Z6206,Z2248,Z2248⟩,⟨Z3470,Z7293,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3784,Z7683,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z5008,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z5505,Z1659,Z1659⟩,⟨Z2634,Z6690,Z2634,Z2634⟩⟩,⟨⟨Z293,(R Z4126 u84 84),Z293,Z293⟩,⟨Z1053,(R (R Z5117 u84 84) u106 106),Z1053,Z1053⟩,⟨(R u109 Z1902 109),(R Z5754 u106 106),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2830,Z6896,Z2830,Z2830⟩⟩,⟨⟨Z436,Z4356,Z436,Z436⟩,⟨Z1212,Z5246,Z1212,Z1212⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),Z7175,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z689,(R Z4714 u124 124),Z689,Z689⟩,⟨(R u28 Z1412 28),(R Z5397 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6334,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3524,Z7423,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,Z7728,(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5040 u124 124),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u36 Z1723 36),(R Z5586 u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2666,Z6777,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z321 71),(R Z4172 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5150 u84 84) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,(R Z5780 u106 106),Z1960,Z1960⟩,⟨Z2916,Z6942,Z2916,Z2916⟩⟩,⟨⟨(R Z518 u12 12),Z4436,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1265 121),Z5307,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z6046,Z2196,Z2196⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z4912 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5414,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2431 109),Z6414,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3581,(R Z7485 u119 119),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z87,Z3875,(R Z7811 u119 119),Z87⟩,⟨(R Z967 u84 84),(R Z5074 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1813 u100 100),Z5620,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2683 36),Z6837,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4248 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),(R Z5175 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5838 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7012,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4556 u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1339 u94 94),(R Z5338 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2226,Z6118,Z2226,Z2226⟩,⟨Z3390,Z7263,Z3390,Z3390⟩⟩,⟨⟨(R Z781 u12 12),Z4941,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1582,Z5442,Z1582,Z1582⟩,⟨(R u46 Z2469 46),Z6506,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3642,Z7544,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,Z7628,(R u1 Z12 1)⟩,⟨Z811,Z4980,Z811,Z811⟩,⟨Z1606,(R Z5492 u124 124),Z1606,Z1606⟩,⟨Z2576,Z6634,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4096,(R Z7852 u119 119),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z988 28),(R Z5099 u84 84),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1834 36),(R Z5712 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z6883 u119 119),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4310,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5215,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,(R (R Z5862 u114 114) u124 124),Z2059,Z2059⟩,⟨(R u121 Z3056 121),Z7119,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u109 Z635 109),Z4619,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1391 u92 92),(R Z5377 u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2256 36),(R Z6230 u119 119),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3488,Z7320,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,Z7703,(R u65 Z28 65)⟩,⟨Z877,(R Z5014 u106 106),Z877,Z877⟩,⟨(R u65 Z1689 65),Z5514,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,(R Z6706 u119 119),Z2643,Z2643⟩⟩,⟨⟨Z297,(R Z4138 u84 84),Z297,Z297⟩,⟨Z1060,(R Z5122 u84 84),Z1060,Z1060⟩,⟨(R u109 Z1911 109),(R (R Z5759 u106 106) u124 124),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2849,(R Z6900 u119 119),Z2849,Z2849⟩⟩,⟨⟨(R u76 Z467 76),(R Z4364 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1224,(R Z5262 u114 114),Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z5994,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3256,Z7189,Z3256,Z3256⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4723 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5401 u124 124),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6354,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3530,Z7442,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R Z7732 u119 119),(R u1 Z44 1)⟩,⟨Z922,(R Z5049 u124 124),Z922,Z922⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z5605,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨Z2670,Z6804,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4182 u84 84) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5154 u84 84) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,(R (R Z5784 u106 106) u124 124),Z1969,Z1969⟩,⟨(R (R Z2925 u119 119) u128 128),Z6957,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4448 u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1274 121),Z5316,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,Z6070,Z2204,Z2204⟩,⟨Z3357,(R Z7226 u119 119),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R Z4917 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1554,(R Z5425 u114 114),Z1554,Z1554⟩,⟨Z2435,Z6434,Z2435,Z2435⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,Z7815,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),(R Z5079 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1817,(R Z5632 u114 114),Z1817,Z1817⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6856,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z342 7),Z4270,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R (R Z5179 u84 84) u114 114),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5842 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7027,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4568 u106 106) u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1344 28),Z5345,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨Z3417,Z7273,Z3417,Z3417⟩⟩,⟨⟨Z787,(R Z4946 u114 114),Z787,Z787⟩,⟨Z1586,Z5460,Z1586,Z1586⟩,⟨Z2489,Z6522,Z2489,Z2489⟩,⟨Z3649,(R Z7560 u119 119),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7639,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4985 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u28 Z1623 28),(R Z5496 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6650 u119 119),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z268,Z4106,Z268,Z268⟩,⟨Z1030,(R (R Z5105 u84 84) u106 106),Z1030,Z1030⟩,⟨(R u36 Z1838 36),(R Z5716 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 Z2806 126),Z6887,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4330 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1195,(R Z5225 u106 106),Z1195,Z1195⟩,⟨Z2072,(R Z5869 u124 124),Z2072,Z2072⟩,⟨(R u121 Z3060 121),Z7153,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z652,(R Z4666 u124 124),Z652,Z652⟩,⟨(R u28 Z1396 28),(R Z5381 u106 106),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u109 Z2334 109),Z6262,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3500,Z7375,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,Z7710,(R u65 Z32 65)⟩,⟨Z887,(R Z5018 u106 106),Z887,Z887⟩,⟨(R u65 Z1698 65),(R (R Z5549 u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6729,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4150 u84 84) u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1073,(R Z5126 u84 84),Z1073,Z1073⟩,⟨Z1925,(R (R Z5772 u106 106) u124 124),Z1925,Z1925⟩,⟨Z2884,(R Z6916 u119 119),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z478 76),(R Z4384 u106 106),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1231 u84 84),(R Z5270 u106 106),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u46 Z2143 46),Z6010,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7201 u119 119),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4732 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5405 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2418,Z6374,Z2418,Z2418⟩,⟨Z3546,Z7466,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R Z7793 u119 119),(R u65 Z64 65)⟩,⟨Z941,(R Z5056 u124 124),Z941,Z941⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R Z5611 u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨Z2675,Z6810,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z330 71),Z4192,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R Z5159 u84 84) u114 114),Z1108,Z1108⟩,⟨(R Z1975 u110 110),(R (R Z5788 u106 106) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2930 u128 128),Z6978,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z531,(R Z4462 u124 124),Z531,Z531⟩,⟨(R u121 Z1280 121),(R Z5321 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,Z6086,Z2213,Z2213⟩,⟨Z3376,Z7243,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1565,Z5432,Z1565,Z1565⟩,⟨(R u109 Z2441 109),Z6458,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3596,Z7499,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4050 u84 84),Z7823,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z5084 u84 84),Z976,Z976⟩,⟨(R u36 Z1822 36),(R Z5636 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),Z6864,(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z362 71),Z4280,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5184 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z5846,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7034,Z3018,Z3018⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4576 u106 106),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1355,Z5349,Z1355,Z1355⟩,⟨Z2239,Z6170,Z2239,Z2239⟩,⟨Z3427,Z7283,Z3427,Z3427⟩⟩,⟨⟨Z794,Z4951,Z794,Z794⟩,⟨Z1591,(R (R Z5467 u106 106) u114 114),Z1591,Z1591⟩,⟨(R (R Z2504 u110 110) u128 128),Z6578,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3663,(R Z7566 u119 119),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7665,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5002 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5501 u124 124),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2620,Z6674,Z2620,Z2620⟩⟩,⟨⟨Z287,(R Z4115 u124 124),Z287,Z287⟩,⟨Z1046,(R Z5111 u84 84),Z1046,Z1046⟩,⟨Z1894,(R (R Z5741 u114 114) u124 124),Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z6892,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4346 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1205,Z5240,Z1205,Z1205⟩,⟨(R Z2079 u100 100),Z5958,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z3204 126),Z7168,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,(R (R Z4687 u114 114) u124 124),Z663,Z663⟩,⟨(R u28 Z1403 28),Z5386,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6302,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3506,Z7398,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,Z7718,(R u1 Z36 1)⟩,⟨Z907,(R Z5027 u124 124),Z907,Z907⟩,⟨(R u65 Z1704 65),(R Z5576 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u119 119),Z6760,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4165 u84 84) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5144 u84 84),Z1077,Z1077⟩,⟨(R u46 Z1942 46),(R (R Z5776 u106 106) u114 114),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6932,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z493,Z4418,Z493,Z493⟩,⟨Z1235,(R Z5292 u114 114),Z1235,Z1235⟩,⟨(R u46 Z2154 46),(R Z6026 u119 119),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3322,Z7208,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),(R Z4907 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,Z5409,Z1487,Z1487⟩,⟨(R Z2427 u45 45),Z6390,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3563,Z7479,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,Z7801,(R u65 Z68 65)⟩,⟨Z958,(R Z5069 u84 84),Z958,Z958⟩,⟨Z1802,(R (R Z5615 u106 106) u124 124),Z1802,Z1802⟩,⟨Z2679,Z6825,Z2679,Z2679⟩⟩,⟨⟨Z334,(R Z4216 u106 106),Z334,Z334⟩,⟨Z1115,(R Z5164 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R (R Z5805 u114 114) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z6988,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4516 u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5325 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2220,Z6102,Z2220,Z2220⟩,⟨Z3384,Z7257,Z3384,Z3384⟩⟩,⟨⟨Z758,(R Z4935 u124 124),Z758,Z758⟩,⟨Z1578,(R Z5437 u114 114),Z1578,Z1578⟩,⟨Z2454,Z6478,Z2454,Z2454⟩,⟨Z3611,Z7520,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4068,Z7830,(R u76 Z178 76)⟩,⟨Z980,(R Z5088 u84 84),Z980,Z980⟩,⟨(R u36 Z1826 36),(R Z5642 u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6870,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4294,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5190 u84 84) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2031 36),(R Z5850 u124 124),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z3022 57),Z7054,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R (R Z4584 u106 106) u124 124),Z599,Z599⟩,⟨Z1381,Z5364,Z1381,Z1381⟩,⟨Z2243,Z6186,Z2243,Z2243⟩,⟨Z3443,(R Z7289 u119 119),Z3443,Z3443⟩⟩,⟨⟨Z798,Z4957,Z798,Z798⟩,⟨Z1597,(R Z5472 u106 106),Z1597,Z1597⟩,⟨(R u57 Z2509 57),(R Z6598 u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,Z7597,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7614,(R u1 Z5 1)⟩,⟨(R u76 Z803 76),(R Z4964 u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1603,(R Z5488 u114 114),Z1603,Z1603⟩,⟨(R u121 Z2548 121),Z6618,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4084 u106 106),(R Z7845 u119 119),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z985 28),(R Z5095 u84 84),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1831 36),(R Z5652 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2764,Z6879,Z2764,Z2764⟩⟩,⟨⟨Z386,(R Z4306 u124 124),Z386,Z386⟩,⟨(R u71 Z1163 71),(R Z5206 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2047 36),(R (R Z5855 u114 114) u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3033 57),(R Z7106 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4614 u124 124),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1388 u92 92),(R Z5373 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2250 36),Z6214,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3471,Z7294,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R Z7684 u119 119),(R u65 Z25 65)⟩,⟨Z859,Z5009,Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z5506 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6694,Z2635,Z2635⟩⟩,⟨⟨Z294,(R Z4128 u84 84),Z294,Z294⟩,⟨Z1054,(R Z5118 u84 84),Z1054,Z1054⟩,⟨Z1903,(R (R Z5755 u106 106) u114 114),Z1903,Z1903⟩,⟨Z2836,Z6897,Z2836,Z2836⟩⟩,⟨⟨Z440,Z4358,Z440,Z440⟩,⟨Z1217,(R Z5258 u106 106),Z1217,Z1217⟩,⟨(R u57 Z2086 57),Z5978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7179,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4715 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5398,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6338,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3525,(R Z7433 u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7729 u119 119),(R u1 Z41 1)⟩,⟨(R Z915 u114 114),(R Z5042 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1724 36),(R Z5598 u106 106),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2667,Z6791,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),(R Z4176 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1099 u54 54),(R (R (R Z5151 u84 84) u106 106) u114 114),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1962,(R (R Z5781 u106 106) u124 124),Z1962,Z1962⟩,⟨Z2917,Z6944,Z2917,Z2917⟩⟩,⟨⟨Z519,Z4441,Z519,Z519⟩,⟨(R u121 Z1268 121),(R Z5310 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨Z3352,Z7223,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),(R Z4914 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5415 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2432,Z6418,Z2432,Z2432⟩,⟨Z3583,Z7486,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,Z7812,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R Z5075 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1814 u100 100),Z5622,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2684,(R Z6838 u119 119),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z339 7),Z4254,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),(R (R Z5176 u84 84) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5839 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7014,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4562 u106 106),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5341,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2230,Z6126,Z2230,Z2230⟩,⟨Z3412,(R Z7264 u119 119),Z3412,Z3412⟩⟩,⟨⟨(R Z783 u12 12),(R Z4942 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1583,(R Z5454 u106 106),Z1583,Z1583⟩,⟨Z2472,Z6510,Z2472,Z2472⟩,⟨Z3644,Z7550,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,Z7630,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4981 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1611 28),Z5493,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6638,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4098 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z989,(R (R Z5100 u84 84) u124 124),Z989,Z989⟩,⟨(R u36 Z1835 36),(R Z5713 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2770 u125 125),Z6884,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4318,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1177 u119 119),Z5218,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2064,(R Z5864 u124 124),Z2064,Z2064⟩,⟨(R u121 Z3057 121),Z7126,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4650 u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1392 u92 92),(R Z5378 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2259 36),Z6234,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3489,Z7351,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,Z7705,(R u65 Z29 65)⟩,⟨Z879,(R (R Z5015 u106 106) u114 114),Z879,Z879⟩,⟨(R u65 Z1692 65),(R Z5515 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,(R Z6710 u119 119),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z304 7),(R Z4139 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R Z5123 u84 84),Z1067,Z1067⟩,⟨(R u109 Z1914 109),(R (R Z5768 u106 106) u114 114),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2850,Z6910,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z469 76),Z4366,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1228,Z5264,Z1228,Z1228⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5998,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7195,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4724 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1447,Z5402,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6358,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3531,(R Z7443 u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3839,Z7772,(R u1 Z45 1)⟩,⟨Z926,Z5051,Z926,Z926⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5606 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2671,(R Z6805 u119 119),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4183 u84 84) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R (R (R Z5155 u84 84) u106 106) u124 124),Z1103,Z1103⟩,⟨(R Z1971 u110 110),(R Z5785 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2926 u119 119) u128 128),Z6959,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),Z4450,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1276 121),(R Z5317 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6074,Z2207,Z2207⟩,⟨Z3372,Z7227,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4919 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1557,Z5427,Z1557,Z1557⟩,⟨(R u109 Z2438 109),Z6442,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3591,Z7493,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R Z7816 u119 119),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5081 u84 84),Z973,Z973⟩,⟨(R u36 Z1819 36),Z5633,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u124 124),Z6858,(R (R (R Z2714 u84 84) u114 114) u124 124),(R (R (R Z2714 u84 84) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4274 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R (R Z5180 u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5843,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7029,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4570 u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1346 28),(R Z5346 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨Z3422,Z7274,Z3422,Z3422⟩⟩,⟨⟨Z788,Z4948,Z788,Z788⟩,⟨Z1588,(R Z5462 u124 124),Z1588,Z1588⟩,⟨Z2498,Z6526,Z2498,Z2498⟩,⟨Z3651,Z7561,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,Z7641,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z4987,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5497 u114 114) u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2613,Z6654,Z2613,Z2613⟩⟩,⟨⟨Z269,Z4108,Z269,Z269⟩,⟨Z1032,(R Z5106 u84 84),Z1032,Z1032⟩,⟨(R u36 Z1839 36),(R Z5732 u114 114),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u126 Z2807 126),Z6888,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4332 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,Z5228,Z1197,Z1197⟩,⟨Z2076,(R Z5871 u124 124),Z2076,Z2076⟩,⟨(R u28 Z3081 28),Z7154,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z653,(R Z4668 u124 124),Z653,Z653⟩,⟨(R u28 Z1398 28),Z5383,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u109 Z2336 109),Z6278,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3501,Z7388,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3822,Z7714,(R u65 Z33 65)⟩,⟨Z888,(R (R Z5019 u106 106) u124 124),Z888,Z888⟩,⟨(R u65 Z1700 65),(R Z5566 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6746,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4152 u84 84) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1074,(R (R Z5138 u84 84) u106 106),Z1074,Z1074⟩,⟨Z1928,(R Z5773 u106 106),Z1928,Z1928⟩,⟨Z2885,Z6918,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z480 76),Z4396,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1232,(R (R Z5271 u106 106) u114 114),Z1232,Z1232⟩,⟨(R u46 Z2147 46),Z6014,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3263 u119 119) u125 125),Z7202,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4904 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5406 u114 114) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2423 u45 45),Z6378,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3547,(R Z7467 u119 119),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R Z7796 u119 119),(R u65 Z65 65)⟩,⟨Z942,(R (R Z5063 u84 84) u106 106),Z942,Z942⟩,⟨Z1765,(R Z5612 u106 106),Z1765,Z1765⟩,⟨(R u36 Z2676 36),Z6814,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u71 Z331 71),Z4194,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1109,(R Z5160 u84 84),Z1109,Z1109⟩,⟨(R Z1976 u110 110),(R Z5796 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2939 57),Z6980,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,(R Z4463 u124 124),Z535,Z535⟩,⟨Z1288,Z5322,Z1288,Z1288⟩,⟨Z2214,Z6090,Z2214,Z2214⟩,⟨Z3378,Z7244,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),Z4926,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1566,(R Z5433 u106 106),Z1566,Z1566⟩,⟨(R u109 Z2443 109),Z6462,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3606,Z7508,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z141,Z4056,Z7825,Z141⟩,⟨Z977,(R Z5085 u84 84),Z977,Z977⟩,⟨(R u36 Z1823 36),Z5637,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),Z6865,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z363 71),Z4286,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R (R Z5185 u84 84) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5847,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z7046,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4580 u106 106),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1358,(R Z5350 u124 124),Z1358,Z1358⟩,⟨Z2240,Z6174,Z2240,Z2240⟩,⟨Z3428,Z7285,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z795 76),Z4953,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1592,(R Z5469 u106 106),Z1592,Z1592⟩,⟨(R Z2505 u128 128),Z6582,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3665,Z7580,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7671,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5005,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5502,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2623,Z6678,Z2623,Z2623⟩⟩,⟨⟨Z288,(R Z4116 u124 124),Z288,Z288⟩,⟨Z1049,(R Z5112 u84 84),Z1049,Z1049⟩,⟨(R Z1895 u45 45),(R Z5745 u124 124),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2821 u114 114),Z6893,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4347 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1206,Z5243,Z1206,Z1206⟩,⟨Z2080,Z5962,Z2080,Z2080⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7169 u119 119),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z679,(R (R Z4688 u114 114) u124 124),Z679,Z679⟩,⟨(R u28 Z1405 28),Z5387,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6318,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3517,Z7409,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,Z7723,(R u1 Z37 1)⟩,⟨(R Z911 u84 84),(R Z5036 u114 114),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1706,(R Z5579 u124 124),Z1706,Z1706⟩,⟨Z2663,Z6761,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4166 u84 84) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z5145 u84 84),Z1079,Z1079⟩,⟨Z1951,(R (R (R Z5777 u106 106) u114 114) u124 124),Z1951,Z1951⟩,⟨(R (R Z2900 u54 54) u64 64),Z6933,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4430 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5296 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2160 u58 58),Z6030,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3326,Z7210,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R Z4908 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,(R Z5410 u124 124),Z1490,Z1490⟩,⟨(R u109 Z2428 109),Z6394,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3564,Z7481,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,Z7806,(R u65 Z69 65)⟩,⟨Z961,(R (R Z5071 u84 84) u124 124),Z961,Z961⟩,⟨Z1803,(R Z5616 u106 106),Z1803,Z1803⟩,⟨(R u36 Z2680 36),Z6827,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4232 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,(R (R Z5172 u84 84) u114 114),Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z5810,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6990,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4547 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1322,Z5326,Z1322,Z1322⟩,⟨Z2222,Z6106,Z2222,Z2222⟩,⟨Z3385,Z7258,Z3385,Z3385⟩⟩,⟨⟨Z773,Z4937,Z773,Z773⟩,⟨Z1579,Z5439,Z1579,Z1579⟩,⟨Z2459,Z6486,Z2459,Z2459⟩,⟨Z3613,(R Z7521 u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4070,(R Z7832 u119 119),(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 Z981 28),(R Z5089 u84 84),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1827 36),(R Z5645 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6872,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4298,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R Z5191 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2035 36),Z5851,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3029 57),Z7068,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z620,(R Z4586 u106 106),Z620,Z620⟩,⟨Z1384,Z5366,Z1384,Z1384⟩,⟨(R u36 Z2244 36),Z6190,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3445,Z7290,Z3445,Z3445⟩⟩,⟨⟨Z799,Z4959,Z799,Z799⟩,⟨Z1598,(R Z5475 u114 114),Z1598,Z1598⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,Z7598,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,Z7615,(R u1 Z6 1)⟩,⟨Z804,Z4965,Z804,Z804⟩,⟨Z1604,Z5490,Z1604,Z1604⟩,⟨(R u121 Z2550 121),Z6622,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4086,Z7849,(R u71 (R u65 Z221 65) 71)⟩,⟨Z986,(R (R Z5096 u84 84) u114 114),Z986,Z986⟩,⟨(R u36 Z1832 36),(R Z5710 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z6880 u119 119),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨Z387,(R Z4307 u124 124),Z387,Z387⟩,⟨(R u71 Z1167 71),Z5207,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,(R (R Z5858 u114 114) u124 124),Z2054,Z2054⟩,⟨(R u57 Z3034 57),Z7107,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z631,(R Z4616 u124 124),Z631,Z631⟩,⟨(R Z1389 u92 92),(R Z5375 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2253 36),Z6218,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3472,Z7303,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,Z7700,(R u65 Z26 65)⟩,⟨Z864,(R Z5010 u124 124),Z864,Z864⟩,⟨(R u1 Z1666 1),(R Z5508 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,(R Z6698 u119 119),Z2637,Z2637⟩⟩,⟨⟨Z295,(R Z4130 u84 84),Z295,Z295⟩,⟨Z1056,(R Z5120 u84 84),Z1056,Z1056⟩,⟨(R u109 Z1905 109),(R Z5757 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2839,Z6898,Z2839,Z2839⟩⟩,⟨⟨Z459,(R Z4362 u124 124),Z459,Z459⟩,⟨Z1222,Z5259,Z1222,Z1222⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5982,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7185,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4716 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1416 28),Z5399,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6342,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3527,Z7435,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,Z7730,(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z5043 u114 114),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u36 Z1726 36),Z5601,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2668,Z6793,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),(R Z4177 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5152 u84 84) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,(R Z5782 u106 106),Z1963,Z1963⟩,⟨Z2920,Z6947,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z520 76),Z4443,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1270 121),Z5313,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2200,Z6058,Z2200,Z2200⟩,⟨Z3353,Z7224,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4915 u84 84) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1499 u125 125),Z5416,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2433,Z6426,Z2433,Z2433⟩,⟨Z3585,(R Z7488 u119 119),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,Z7813,(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z5077 u84 84),Z969,Z969⟩,⟨(R Z1815 u100 100),(R Z5623 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2685 36),Z6852,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4262,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),(R Z5177 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5840 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z7017,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4564 u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1341,(R Z5342 u106 106),Z1341,Z1341⟩,⟨Z2232,Z6138,Z2232,Z2232⟩,⟨Z3413,Z7268,Z3413,Z3413⟩⟩,⟨⟨(R Z784 u12 12),Z4943,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1584,Z5457,Z1584,Z1584⟩,⟨Z2485,Z6514,Z2485,Z2485⟩,⟨Z3645,Z7555,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,Z7634,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4982,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u28 Z1612 28),(R Z5494 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6642,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z247,(R Z4100 u114 114),Z247,Z247⟩,⟨(R u28 Z990 28),(R Z5101 u84 84),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1836 36),(R Z5714 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2771 u119 119) u125 125),Z6885,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u1 Z405 1),Z4319,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R Z5220 u124 124),Z1182,Z1182⟩,⟨Z2070,(R Z5866 u124 124),Z2070,Z2070⟩,⟨(R u121 Z3058 121),(R Z7127 u119 119),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4652 u114 114),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1393,(R Z5379 u106 106),Z1393,Z1393⟩,⟨(R u76 Z2275 76),Z6246,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3493,Z7367,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,Z7707,(R u65 Z30 65)⟩,⟨Z882,(R Z5016 u106 106),Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5519 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z6713,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z306 7),(R Z4140 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R Z5124 u84 84),Z1070,Z1070⟩,⟨Z1920,(R Z5769 u106 106),Z1920,Z1920⟩,⟨Z2851,Z6913,Z2851,Z2851⟩⟩,⟨⟨Z472,Z4370,Z472,Z472⟩,⟨(R Z1229 u84 84),(R Z5266 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6002,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7198,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z705,(R Z4730 u124 124),Z705,Z705⟩,⟨Z1461,(R Z5403 u114 114),Z1461,Z1461⟩,⟨Z2401,Z6366,Z2401,Z2401⟩,⟨Z3534,Z7457,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z7778,(R u65 Z62 65)⟩,⟨Z938,(R Z5052 u124 124),Z938,Z938⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5608 u106 106),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2673,Z6807,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4184 u84 84) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R (R Z5156 u84 84) u106 106),Z1105,Z1105⟩,⟨(R Z1972 u110 110),(R (R Z5786 u106 106) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2928 u119 119) u128 128),Z6969,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),Z4454,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1277 121),Z5318,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6078,Z2210,Z2210⟩,⟨Z3373,(R Z7237 u119 119),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4921,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1560,(R Z5429 u124 124),Z1560,Z1560⟩,⟨(R u109 Z2439 109),(R Z6446 u119 119),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3593,Z7494,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R Z7817 u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,(R (R Z5082 u84 84) u114 114),Z974,Z974⟩,⟨(R u36 Z1820 36),Z5634,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z6859,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4276 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5844,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7030 u119 119),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4572 u106 106),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1347 28),Z5347,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2237,Z6162,Z2237,Z2237⟩,⟨Z3424,Z7275,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z790 76),Z4949,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1589,(R Z5464 u106 106),Z1589,Z1589⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6530 u119 119),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3656,Z7562,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7659 u119 119),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4989 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,(R Z5498 u114 114),Z1640,Z1640⟩,⟨Z2616,Z6658,Z2616,Z2616⟩⟩,⟨⟨Z270,Z4112,Z270,Z270⟩,⟨Z1038,(R Z5108 u84 84),Z1038,Z1038⟩,⟨Z1871,(R Z5736 u124 124),Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z6889,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1200,(R Z5233 u124 124),Z1200,Z1200⟩,⟨(R Z2077 u100 100),(R Z5872 u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u28 Z3091 28),Z7165,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z654,(R Z4684 u114 114),Z654,Z654⟩,⟨(R u28 Z1399 28),(R Z5384 u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u109 Z2339 109),Z6286,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3503,Z7390,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7716,(R u65 Z34 65)⟩,⟨Z890,(R Z5020 u106 106),Z890,Z890⟩,⟨(R u65 Z1701 65),(R Z5570 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u119 119),Z6752,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4154 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1075,(R Z5141 u84 84),Z1075,Z1075⟩,⟨Z1931,(R (R Z5774 u106 106) u114 114),Z1931,Z1931⟩,⟨Z2888,Z6919,Z2888,Z2888⟩⟩,⟨⟨Z483,(R Z4414 u124 124),Z483,Z483⟩,⟨(R Z1233 u84 84),(R (R Z5275 u106 106) u124 124),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u46 Z2149 46),Z6018,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3318,Z7206,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R Z4905 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1484,(R Z5407 u114 114),Z1484,Z1484⟩,⟨(R Z2425 u45 45),Z6382,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3548,Z7469,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7798,(R u65 Z66 65)⟩,⟨Z943,(R Z5066 u84 84),Z943,Z943⟩,⟨(R u36 Z1773 36),(R Z5613 u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2677,Z6815,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z332 71),Z4196,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1112,(R Z5162 u84 84),Z1112,Z1112⟩,⟨Z1977,(R Z5800 u124 124),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6981 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z538,(R Z4464 u124 124),Z538,Z538⟩,⟨(R u28 Z1290 28),Z5323,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2216,Z6094,Z2216,Z2216⟩,⟨Z3380,Z7246,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),(R Z4927 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1574,Z5434,Z1574,Z1574⟩,⟨Z2444,Z6466,Z2444,Z2444⟩,⟨Z3609,Z7510,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4062,Z7828,(R u36 Z160 36)⟩,⟨(R u28 Z978 28),(R (R Z5086 u84 84) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1824 36),(R Z5640 u114 114),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2719,Z6866,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),Z4288,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R (R Z5188 u84 84) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z5848 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7051,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4582 u106 106) u124 124),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1378,Z5351,Z1378,Z1378⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨Z3430,(R Z7286 u119 119),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z796 76),Z4955,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1594,(R Z5470 u106 106),Z1594,Z1594⟩,⟨(R (R Z2506 u110 110) u128 128),Z6586,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3666,Z7584,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R Z7672 u119 119),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5006 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5503,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2629,Z6682,Z2629,Z2629⟩⟩,⟨⟨Z289,Z4120,Z289,Z289⟩,⟨Z1050,(R (R Z5113 u84 84) u124 124),Z1050,Z1050⟩,⟨(R Z1897 u45 45),(R Z5750 u124 124),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2826,Z6894,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),Z4350,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1207,Z5244,Z1207,Z1207⟩,⟨(R Z2081 u100 100),Z5966,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3211,Z7170,Z3211,Z3211⟩⟩,⟨⟨Z680,(R Z4702 u124 124),Z680,Z680⟩,⟨(R u28 Z1407 28),(R Z5388 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6322,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3519,Z7411,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,Z7725,(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u114 114),Z5037,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1712,(R Z5582 u124 124),Z1712,Z1712⟩,⟨(R Z2664 u119 119),Z6762,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4167 u84 84) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R (R Z5146 u84 84) u124 124),Z1082,Z1082⟩,⟨Z1953,(R (R Z5778 u106 106) u114 114),Z1953,Z1953⟩,⟨(R Z2903 u64 64),Z6939,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4432 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1242 57),Z5297,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨Z3328,Z7213,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),(R Z4910 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5412,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u109 Z2429 109),(R Z6398 u119 119),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3566,(R Z7482 u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7808,(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z5072 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1805,Z5618,Z1805,Z1805⟩,⟨Z2681,Z6831,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z336 7),Z4240,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R Z5173 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R Z5812 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6991 u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4548 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5330 u106 106),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2223,Z6110,Z2223,Z2223⟩,⟨Z3386,Z7261,Z3386,Z3386⟩⟩,⟨⟨(R Z779 u12 12),Z4938,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1580,Z5440,Z1580,Z1580⟩,⟨Z2461,(R Z6490 u119 119),Z2461,Z2461⟩,⟨Z3619,Z7535,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4072,Z7838,(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,(R Z5091 u84 84),Z982,Z982⟩,⟨(R u36 Z1828 36),(R Z5648 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6874,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4300,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R (R Z5192 u84 84) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2041 36),(R Z5852 u124 124),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3030 57),Z7080,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4588 u106 106),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1385,Z5369,Z1385,Z1385⟩,⟨Z2245,Z6198,Z2245,Z2245⟩,⟨Z3446,(R Z7291 u119 119),Z3446,Z3446⟩⟩,⟨⟨Z800,(R Z4960 u114 114),Z800,Z800⟩,⟨Z1600,Z5476,Z1600,Z1600⟩,⟨(R u57 Z2518 57),Z6606,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,Z7601,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7625,(R u1 Z7 1)⟩,⟨Z808,(R Z4977 u124 124),Z808,Z808⟩,⟨Z1605,Z5491,Z1605,Z1605⟩,⟨(R u121 Z2551 121),(R Z6626 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4094,(R Z7851 u119 119),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),(R Z5098 u84 84),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1833 36),(R (R Z5711 u106 106) u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2767 u119 119) u125 125),Z6881,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z5212 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R (R Z5860 u114 114) u124 124),Z2058,Z2058⟩,⟨(R u121 Z3055 121),(R Z7117 u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4618,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1390 u92 92),(R (R Z5376 u106 106) u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2254,Z6226,Z2254,Z2254⟩,⟨Z3473,Z7307,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,Z7701,(R u65 Z27 65)⟩,⟨Z875,Z5011,Z875,Z875⟩,⟨(R u1 Z1672 1),(R Z5511 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,Z6702,Z2642,Z2642⟩⟩,⟨⟨Z296,(R Z4131 u84 84),Z296,Z296⟩,⟨Z1058,(R (R Z5121 u84 84) u114 114),Z1058,Z1058⟩,⟨(R u109 Z1908 109),(R Z5758 u106 106),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2848,Z6899,Z2848,Z2848⟩⟩,⟨⟨(R Z461 u12 12),(R Z4363 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1223,Z5261,Z1223,Z1223⟩,⟨(R u121 Z2123 121),Z5986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7186,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4722 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5400,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6350,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3528,Z7440,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R Z7731 u119 119),(R u1 Z43 1)⟩,⟨Z917,(R (R Z5045 u114 114) u124 124),Z917,Z917⟩,⟨Z1729,(R Z5602 u114 114),Z1729,Z1729⟩,⟨(R u36 Z2669 36),Z6795,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4179 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5153 u84 84) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,(R Z5783 u106 106),Z1966,Z1966⟩,⟨Z2923,Z6955,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z522 76),Z4444,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1271 121),Z5314,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2202,Z6066,Z2202,Z2202⟩,⟨Z3355,Z7225,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),(R Z4916 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,(R Z5417 u124 124),Z1553,Z1553⟩,⟨Z2434,Z6430,Z2434,Z2434⟩,⟨Z3586,Z7490,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R Z7814 u119 119),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R (R Z5078 u84 84) u106 106),Z971,Z971⟩,⟨(R Z1816 u100 100),Z5624,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u36 Z2686 36),Z6854,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u7 Z341 7),Z4264,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),(R (R Z5178 u84 84) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5841 u114 114) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7018,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4566 u106 106) u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1342 28),Z5343,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2233,Z6142,Z2233,Z2233⟩,⟨Z3415,Z7270,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z785 76),Z4945,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1585,(R Z5458 u114 114),Z1585,Z1585⟩,⟨Z2487,Z6518,Z2487,Z2487⟩,⟨Z3647,Z7559,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7636,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4984,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,(R Z5495 u114 114),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),Z6646,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z4102,Z267,Z267⟩,⟨Z1023,(R Z5102 u84 84),Z1023,Z1023⟩,⟨(R u36 Z1837 36),(R (R Z5715 u106 106) u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 Z2800 126),Z6886,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4326,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1193,Z5221,Z1193,Z1193⟩,⟨Z2071,(R Z5868 u124 124),Z2071,Z2071⟩,⟨(R u121 Z3059 121),Z7143,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z646,Z4656,Z646,Z646⟩,⟨(R u28 Z1395 28),(R (R Z5380 u106 106) u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6258,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3498,Z7373,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,Z7708,(R u65 Z31 65)⟩,⟨Z885,(R Z5017 u106 106),Z885,Z885⟩,⟨(R u65 Z1695 65),(R (R Z5545 u106 106) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,Z6727,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z308 7),(R Z4148 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,(R (R Z5125 u84 84) u124 124),Z1072,Z1072⟩,⟨Z1924,(R Z5770 u106 106),Z1924,Z1924⟩,⟨Z2878,Z6915,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z477 76),(R Z4382 u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1230 u84 84),Z5267,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u46 Z2141 46),Z6006,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7200,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4731 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5404 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2407,Z6370,Z2407,Z2407⟩,⟨Z3545,Z7464,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z7792,(R u65 Z63 65)⟩,⟨Z940,(R Z5054 u124 124),Z940,Z940⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5610 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u36 Z2674 36),Z6809,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4187 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1106,(R Z5158 u84 84),Z1106,Z1106⟩,⟨(R Z1974 u110 110),(R Z5787 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2929 u119 119) u128 128),Z6971,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z529 76),Z4456,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1279 121),Z5320,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6082,Z2212,Z2212⟩,⟨Z3375,Z7241,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1563,Z5430,Z1563,Z1563⟩,⟨(R u109 Z2440 109),Z6450,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3594,Z7496,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,Z7821,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),(R Z5083 u84 84),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1821 36),Z5635,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),Z6861,(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z361 71),Z4278,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R (R Z5182 u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5845 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7032,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4574 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1349 28),Z5348,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2238,(R Z6166 u119 119),Z2238,Z2238⟩,⟨Z3425,(R Z7277 u119 119),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z791 76),(R Z4950 u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1590,(R Z5466 u106 106),Z1590,Z1590⟩,⟨(R (R Z2503 u110 110) u128 128),Z6570,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3661,(R Z7563 u119 119),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,Z7663,(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4990,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5499,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2619,Z6666,Z2619,Z2619⟩⟩,⟨⟨Z272,(R Z4114 u124 124),Z272,Z272⟩,⟨Z1044,(R (R Z5109 u84 84) u114 114),Z1044,Z1044⟩,⟨(R Z1893 u45 45),(R Z5738 u114 114),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2813 126),Z6890,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1203,(R Z5237 u106 106),Z1203,Z1203⟩,⟨(R Z2078 u100 100),Z5954,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7166 u119 119),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4686 u114 114) u124 124),Z657,Z657⟩,⟨(R u28 Z1401 28),Z5385,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6294,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3505,Z7393,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3824,(R Z7717 u119 119),Z35⟩,⟨Z895,Z5022,Z895,Z895⟩,⟨(R u65 Z1703 65),(R (R Z5575 u114 114) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u119 119),Z6755,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R (R Z5142 u84 84) u114 114),Z1076,Z1076⟩,⟨Z1937,(R (R Z5775 u106 106) u114 114),Z1937,Z1937⟩,⟨Z2897,Z6928,Z2897,Z2897⟩⟩,⟨⟨(R Z491 u106 106),(R Z4415 u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1234 u84 84),(R Z5276 u106 106),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨Z3319,Z7207,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4906 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1485,Z5408,Z1485,Z1485⟩,⟨Z2426,Z6386,Z2426,Z2426⟩,⟨Z3550,Z7470,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,Z7799,(R u65 Z67 65)⟩,⟨Z956,(R (R Z5067 u84 84) u114 114),Z956,Z956⟩,⟨Z1791,(R Z5614 u106 106),Z1791,Z1791⟩,⟨(R u36 Z2678 36),Z6816,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4214 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R (R Z5163 u84 84) u124 124),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5802 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6983,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,Z4466,Z545,Z545⟩,⟨(R u28 Z1302 28),Z5324,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2217,(R Z6098 u119 119),Z2217,Z2217⟩,⟨Z3382,(R Z7247 u119 119),Z3382,Z3382⟩⟩,⟨⟨Z754,(R Z4931 u114 114),Z754,Z754⟩,⟨Z1575,Z5436,Z1575,Z1575⟩,⟨Z2452,Z6474,Z2452,Z2452⟩,⟨Z3610,Z7518,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4064,(R Z7829 u119 119),(R Z162 u12 12)⟩,⟨(R u28 Z979 28),(R Z5087 u84 84),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1825 36),(R (R Z5641 u114 114) u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2735,Z6867,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),(R Z4290 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5189 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z5849,Z2030,Z2030⟩,⟨(R u57 Z3021 57),(R Z7052 u119 119),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4583 u106 106) u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1379,(R Z5363 u106 106),Z1379,Z1379⟩,⟨Z2242,Z6182,Z2242,Z2242⟩,⟨Z3441,Z7288,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z797 76),(R Z4956 u106 106),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1595,(R (R Z5471 u106 106) u124 124),Z1595,Z1595⟩,⟨Z2507,Z6594,Z2507,Z2507⟩,⟨Z3668,Z7586,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,Z7680,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5007,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5504 u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2632,(R Z6686 u119 119),Z2632,Z2632⟩⟩,⟨⟨Z291,(R Z4124 u84 84),Z291,Z291⟩,⟨Z1051,(R Z5116 u84 84),Z1051,Z1051⟩,⟨(R u109 Z1899 109),(R Z5752 u124 124),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2827,Z6895,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z431 65),Z4354,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R Z5245 u124 124),Z1210,Z1210⟩,⟨(R Z2082 u100 100),Z5970,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3231,(R Z7172 u119 119),Z3231,Z3231⟩⟩,⟨⟨Z683,Z4706,Z683,Z683⟩,⟨(R u28 Z1409 28),Z5389,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6330,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3521,Z7421,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R Z7726 u119 119),(R u1 Z39 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z5038,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u36 Z1714 36),(R Z5584 u124 124),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2665 u119 119),Z6767,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4168 u84 84) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R (R Z5148 u84 84) u106 106),Z1088,Z1088⟩,⟨Z1954,(R Z5779 u106 106),Z1954,Z1954⟩,⟨(R (R Z2904 u54 54) u64 64),Z6941,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4434,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5301 u114 114) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6042,Z2194,Z2194⟩,⟨Z3335,Z7218,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4911 u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5413 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u109 Z2430 109),Z6406,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3568,Z7484,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7810,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z5073 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1808,(R Z5619 u114 114),Z1808,Z1808⟩,⟨(R u36 Z2682 36),Z6835,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4247 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),(R Z5174 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5816 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z7001,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4554 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5333,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2224,Z6114,Z2224,Z2224⟩,⟨Z3388,Z7262,Z3388,Z3388⟩⟩,⟨⟨(R Z780 u12 12),Z4939,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1581,(R Z5441 u124 124),Z1581,Z1581⟩,⟨Z2463,Z6502,Z2463,Z2463⟩,⟨Z3620,Z7537,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4080,Z7843,(R u7 (R u1 Z205 1) 7)⟩,⟨Z983,(R (R Z5092 u84 84) u106 106),Z983,Z983⟩,⟨(R u36 Z1829 36),Z5649,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6876,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4302,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R Z5198 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2042 36),(R Z5853 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3031 57),Z7093,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z625 u45 45),Z4594,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1386,(R Z5371 u124 124),Z1386,Z1386⟩,⟨(R u36 Z2247 36),Z6202,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3469,(R Z7292 u119 119),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z801 76),Z4962,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1601,Z5477,Z1601,Z1601⟩,⟨(R u121 Z2544 121),Z6610,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3708,Z7603,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35784 ok35784)
