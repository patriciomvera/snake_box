import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35901 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342681) (lf 7969849206241004863510) (lf 155653)) (node (lf 15235080355) (lf 8412526031313100505116) (lf 15235080355) (lf 15235080355)) (node (lf 121509793800333) (lf 123157785346106) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266164902) (lf 1044925281758674980) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 963853892201398296) (lf 8560262115688654241824) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 1116991671687872556) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 1053958868554301524) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007715) (lf 5460866824533992112136) (lf 1007715) (lf 1007715))) (node (node (lf 117110136348821) (lf 14630838362) (lf 117110136348821) (lf 117110136348821)) (node (lf 2105535) (lf 1035926877187260468) (lf 2105535) (lf 2105535)) (node (lf 15101272217) (lf 128658296356966) (lf 15101272217) (lf 15101272217)) (node (lf 2105595) (lf 7305766411889671651336) (lf 2105595) (lf 2105595))) (node (node (lf 119859250954395) (lf 8043618169236979400728) (lf 119859250954395) (lf 119859250954395)) (node (lf 15638077639) (lf 102262098051126) (lf 15638077639) (lf 15638077639)) (node (lf 9445746397716005126304) (lf 1130512368053829652) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522851) (lf 8560172032700990390284) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1597575) (lf 3506533) (lf 8781559988681230073878) (lf 1597575)) (node (lf 1026919682161262724) (lf 7822257242551085383708) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6375989319) (lf 954875278705459276) (lf 6375989319) (lf 6375989319)) (node (lf 16712016101) (lf 1130511270018580522) (lf 16712016101) (lf 16712016101))) (node (node (lf 647215) (lf 126452897726508) (lf 7674755353052736733222) (lf 647215)) (node (lf 134152566751396) (lf 1053944574500093996) (lf 134152566751396) (lf 134152566751396)) (node (lf 65427317907479) (lf 1026938370301657174) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056419) (lf 8559955857719852957704) (lf 2056419) (lf 2056419))) (node (node (lf 963853893275631750) (lf 1117021359509012586) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161633475) (lf 8633995059783214399540) (lf 14161633475) (lf 14161633475)) (node (lf 9224371956933029609626) (lf 1103464381204840456) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 8560199052099731406856) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 8634031073187070640152) (lf 86322065875085) (lf 86322065875085)) (node (lf 972891882010476680) (lf 116555749425206) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7674611227969055965204) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 8560172040397571784730) (lf 10000343173)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 8634112166567665778764) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224444023324234498250) (lf 1130534361105285182) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 12013707411) (lf 112159246352438) (lf 8560289142783976652842) (lf 12013707411)) (node (lf 171531867439128) (lf 981902372551442476) (lf 171531867439128) (lf 171531867439128)) (node (lf 9076798001593970114710) (lf 125358956118106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7305604282303086018568) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 918817891967926296) (lf 5972893717) (lf 5972893717)) (node (lf 125907840311491) (lf 117659824472116) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034719) (lf 1103496267042521096) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244301) (lf 7010429357724455305228) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1008889886931681304) (lf 4228112407) (lf 4228112407)) (node (lf 129206375243971) (lf 14630469686) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307497435301) (lf 1130534358689366042) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 6051252714582900473878) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3187075) (lf 7453340377673756033056) (lf 1122313)) (node (lf 1351112876580225060) (lf 9150620974244193681436) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 14698602707) (lf 9150566961834990714964) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 1130525565817438282) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83417800140907063963435012) (lf 12483354682) (lf 8781587038866296668234) (lf 83417800140907063963435012)) (node (lf 1126004372998078618) (lf 126451354222636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384981) (lf 126458870415456) (lf 14564384981) (lf 14564384981)) (node (lf 141303956185305) (lf 7231862342004387381256) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972865490711134344) (lf 810731503327019032) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12027736546106338197510) (lf 9150620987438333214772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332690018337) (lf 738667312957390860) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522841) (lf 7969669056758351577100) (lf 3522841) (lf 3522841))) (node (node (lf 15100813465) (lf 136349643374616) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 128650377510966) (lf 44535388872717) (lf 44535388872717)) (node (lf 65427854647335) (lf 1071944680097038368) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178833) (lf 7010510428015306260502) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 7453367393773962166294) (lf 286731)) (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 9150611983537613340730) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500755045) (lf 1103486373450989606) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 83571944325144) (lf 8191102056431446442020) (lf 112710479093893)) (node (lf 12550824083) (lf 117653515976748) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 14227996756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811059) (lf 7453115184498247565320) (lf 811059) (lf 811059))) (node (node (lf 7822230220957885309074) (lf 1035953267681312868) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1597507) (lf 12080037940) (lf 1597507) (lf 1597507)) (node (lf 1794139) (lf 1117021358502314090) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 7453367386077380771848) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 837753101091291160) (lf 18143888236565) (lf 18143888236565)) (node (lf 15637995657) (lf 1008918473160097846) (lf 15637995657) (lf 15637995657)) (node (lf 6913040483) (lf 1130525562193559572) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 8560226075896518934540) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950718084) (lf 3309929) (lf 8191327228716233981974) (lf 873787397950718084)) (node (lf 10847144912193109417990) (lf 837755300114546716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448519) (lf 963882477960216652) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 936842189236469802) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 918833289090400308) (lf 8560262118987189125158) (lf 1140957193)) (node (lf 3691405351) (lf 954875276826345516) (lf 3691405351) (lf 3691405351)) (node (lf 122610110881991) (lf 9150621006130030886998) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 6124994647185017716744) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 702645107706527768) (lf 18143619768341) (lf 18143619768341)) (node (lf 46734412128323) (lf 7896161325630509187124) (lf 46734412128323) (lf 46734412128323)) (node (lf 14832853205) (lf 720650715424620552) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 8781587002582412951560) (lf 3326211) (lf 3326211))) (node (node (lf 720662262378037388) (lf 8265105198911463276568) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1044953874766004360) (lf 1008923970718318646) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1876069) (lf 1130522263792844822) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 8781695095570539806740) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 8560289133987883630618) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 8486484144393913319452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085573325) (lf 1053954470507790412) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224444022773874507946) (lf 1130514570432561222) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161207443) (lf 126452897726518) (lf 8560262132181328658494) (lf 14161207443)) (node (lf 34638710399003) (lf 14362001452) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106603545) (lf 128657491050586) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 6125039683181291503624) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893705) (lf 1026904284635430936) (lf 5972893705) (lf 5972893705)) (node (lf 13758931077) (lf 9150566944242804670516) (lf 13758931077) (lf 13758931077)) (node (lf 12913148743045081579550) (lf 1103503963624030216) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244303) (lf 7674512144379207122956) (lf 3244303) (lf 3244303))) (node (node (lf 18144022470681) (lf 8634103130781108699160) (lf 18144022470681) (lf 18144022470681)) (node (lf 129207314800843) (lf 123152819290166) (lf 129207314800843) (lf 129207314800843)) (node (lf 9003074083391570215076) (lf 1130496975696117792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 7305631311597431685142) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188963496369373188) (lf 3416479) (lf 7453367399271520305184) (lf 1188963496369373188)) (node (lf 4228243499) (lf 1116978477548830748) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1008922872280514644) (lf 14698569875) (lf 14698569875)) (node (lf 16040935630) (lf 1103503968455868496) (lf 16040935630) (lf 16040935630))) (node (node (lf 117108257235091) (lf 1026937272333533268) (lf 8191327260602071187536) (lf 117108257235091)) (node (lf 4094124061) (lf 1117021358502264876) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930391) (lf 15033303136) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933528) (lf 6272640657369000624136) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 50031738724379) (lf 918817891968008216) (lf 50031738724379) (lf 50031738724379)) (node (lf 14430036163) (lf 128654940913716) (lf 14430036163) (lf 14430036163)) (node (lf 1585320401457315872) (lf 1130512367516958732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277083) (lf 6125039685380314759180) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 954848888547016732) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920055308) (lf 917558) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 128108608413863) (lf 1103486373316771876) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 7674593214670058078230) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 7453376400973216923670) (lf 548899)) (node (lf 10773348927598900822020) (lf 963856087936057372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 1053944574903140410) (lf 1695823) (lf 1695823)) (node (lf 1621361843598311524) (lf 1103496269055787046) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13691486349) (lf 85770967105564) (lf 8781650068370359042084) (lf 13691486349)) (node (lf 3557187605) (lf 128649974431788) (lf 3557187605) (lf 3557187605)) (node (lf 52232775721031) (lf 9150566962934502342742) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 5534689829625983565832) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 1117018060974129252) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 8264979113515059462196) (lf 5033746499) (lf 5033746499)) (node (lf 12765696389844703002698) (lf 134699302215688) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1941725) (lf 7453376393276635529224) (lf 1941725) (lf 1941725))) (node (node (lf 33537051025421) (lf 8633995044390051610648) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638143173) (lf 112157702848566) (lf 15638143173) (lf 15638143173)) (node (lf 7181459523) (lf 1103469879702585366) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 5682272796012252938260) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 7010483408616565243930) (lf 2483101701)) (node (lf 1368229) (lf 918820093407363100) (lf 1368229) (lf 1368229)) (node (lf 14966972619) (lf 119860458373196) (lf 14966972619) (lf 14966972619)) (node (lf 13355992209000575549514) (lf 1130531061228175402) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 5435957257) (lf 98965107114036) (lf 7674728333653995716650) (lf 5435957257)) (node (lf 3691307031) (lf 13690830892) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631495) (lf 128657222615126) (lf 122609976631495) (lf 122609976631495)) (node (lf 991349) (lf 7305586267904576503816) (lf 991349) (lf 991349))) (node (node (lf 2214797335) (lf 7895909108658213191704) (lf 2214797335) (lf 2214797335)) (node (lf 55531042021381) (lf 954862084565925940) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305037) (lf 1103473177297993736) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 8781650052977196253192) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489035404) (lf 963853890657894424) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829979607107) (lf 117655261069366) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731139018789) (lf 1130493676758532122) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 7231817313704694988822) (lf 3211583) (lf 3211583)))) (node (node (node (lf 73735) (lf 3506547) (lf 7010510433512864399392) (lf 73735)) (node (lf 12483649698) (lf 1008892085954936860) (lf 12483649698) (lf 12483649698)) (node (lf 1728595) (lf 136353133035596) (lf 1728595) (lf 1728595)) (node (lf 130307833233612) (lf 1103503967784779846) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1220629) (lf 7516635147) (lf 8191327254005001420868) (lf 1220629)) (node (lf 34638576115739) (lf 1117015860944044076) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 8486529217773582450784) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 7305631303900850290696) (lf 16712130775) (lf 16712130775))) (node (node (lf 119307280507029) (lf 10200907800) (lf 119307280507029) (lf 119307280507029)) (node (lf 125908377247941) (lf 1008905280094470196) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610245099727) (lf 1071931486360158216) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 8781316788803793485836) (lf 3195157) (lf 3195157))) (node (node (lf 87046200935750735069642768) (lf 1035911484695953432) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1053955576194228418) (lf 1053967664244621366) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 57731273482311) (lf 1130512368859136032) (lf 57731273482311) (lf 57731273482311)) (node (lf 3244363) (lf 8191075027137100775446) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106507) (lf 3539325) (lf 7674737335355692335136) (lf 106507)) (node (lf 7449600047) (lf 837768490630152236) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623812) (lf 8634103163766457532500) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1657386792662138960) (lf 1130534362313244752) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 86321931657349) (lf 14228185172) (lf 8781695132953935151192) (lf 86321931657349)) (node (lf 11658617006051033448476) (lf 16643981356) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 136903762043033) (lf 126459138850916) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007707) (lf 7453232278088559411208) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897477251082) (lf 1008889885857595416) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15503909063) (lf 918836583665713206) (lf 15503909063) (lf 15503909063)) (node (lf 123710025179345) (lf 972854493581082636) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 7674566187574735667212) (lf 3490077) (lf 3490077))) (node (node (lf 3422904355) (lf 85769423519772) (lf 3422904355) (lf 3422904355)) (node (lf 114912724082829) (lf 112162668904506) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941383) (lf 1130512369127571492) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 8781397859094644441110) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 8781541974282720559126) (lf 1335429)) (node (lf 12148056197) (lf 1053928081825644572) (lf 12148056197) (lf 12148056197)) (node (lf 7449747535) (lf 136351925076026) (lf 7449747535) (lf 7449747535)) (node (lf 15638257893) (lf 1130525563401519142) (lf 15638257893) (lf 15638257893))) (node (node (lf 647185) (lf 98965106622508) (lf 7969849215037097885734) (lf 647185)) (node (lf 3557072917) (lf 918836583665713196) (lf 3557072917) (lf 3557072917)) (node (lf 52232641470487) (lf 1008923971792142422) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056439) (lf 6124985639985762959368) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279848181766) (lf 1117019160485757030) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14161584323) (lf 9150422829054728552500) (lf 14161584323) (lf 14161584323)) (node (lf 122610245066907) (lf 138000118751274) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105569) (lf 8560181037701221892104) (lf 2105569) (lf 2105569))) (node (node (lf 10478020865789331144716) (lf 7896161310237346398232) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14564335753) (lf 1008922871206674486) (lf 14564335753) (lf 14564335753)) (node (lf 15369789635) (lf 1103473178237517846) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7969669061156398088212) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 8560009910810986151962) (lf 4630618117)) (node (lf 1351817) (lf 8412670146501176623132) (lf 1351817) (lf 1351817)) (node (lf 16040845519) (lf 8486529206778466173004) (lf 16040845519) (lf 16040845519)) (node (lf 131407546245291) (lf 1130517868430622782) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1812111379) (lf 12080701492) (lf 8560226092389193351210) (lf 1812111379)) (node (lf 8120623129) (lf 1053958868151468076) (lf 8120623129) (lf 8120623129)) (node (lf 9076798002144061571270) (lf 8486511200076538052698) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2040053) (lf 8191029983444245594120) (lf 2040053) (lf 2040053))) (node (node (lf 5972893719) (lf 85772107743256) (lf 5972893719) (lf 5972893719)) (node (lf 13758931139) (lf 8412679166894570913844) (lf 13758931139) (lf 13758931139)) (node (lf 14832738461) (lf 1103489669972656136) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 5903624713299868942348) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 9150566928849641881624) (lf 6375612447) (lf 6375612447)) (node (lf 113813212455107) (lf 1035947767908483126) (lf 113813212455107) (lf 113813212455107)) (node (lf 13134604253569890156580) (lf 1130512368456482842) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3350935) (lf 7969687076654419230742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3424633) (lf 8560036935707285307424) (lf 1122439)) (node (lf 128655344099490) (lf 1026906484464451612) (lf 128655344099490) (lf 128655344099490)) (node (lf 14430150867) (lf 8634040113371674230868) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833839) (lf 1130517869235929162) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46731190542357) (lf 954865384644313146) (lf 8560262136579375169606) (lf 46731190542357)) (node (lf 94905178115550791936065562) (lf 125351842578476) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691792317210438565912) (lf 125359358771296) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8121147497) (lf 8191075019440519381000) (lf 8121147497) (lf 8121147497))) (node (node (lf 119307817394325) (lf 8264952076524132401176) (lf 119307817394325) (lf 119307817394325)) (node (lf 8412670172895966150788) (lf 1026919678603984948) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123160269340878) (lf 666609718919331852) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227927) (lf 7231799293808627335180) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164750401552) (lf 9150638986443679940632) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1679437) (lf 1053968763756265526) (lf 1679437) (lf 1679437)) (node (lf 61029808365639) (lf 1130517866417356832) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391821) (lf 7010501420816051503126) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 810731504870522904) (lf 8560199065293870940192) (lf 1155085)) (node (lf 3959857203) (lf 1008905279020367916) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 8634112170965712289876) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974965) (lf 1103509466953613406) (lf 974965) (lf 974965))) (node (node (lf 117108257235077) (lf 117656804786262) (lf 117108257235077) (lf 117108257235077)) (node (lf 1432179319744348190) (lf 963869282075590708) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 16711885013) (lf 1117018059967430756) (lf 16711885013) (lf 16711885013)) (node (lf 2056379) (lf 8781397851398063046664) (lf 2056379) (lf 2056379))) (node (node (lf 120409073885339) (lf 83570400346136) (lf 120409073885339) (lf 120409073885339)) (node (lf 14564253893) (lf 1008908577555300406) (lf 14564253893) (lf 14564253893)) (node (lf 123709622460577) (lf 1130534357749841932) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 8560027917512914272268) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 6862999529118679597084) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 9150566947541339553850) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394310) (lf 1130517866685792292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 7231979443291280621590) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 8191210135125922136086) (lf 286725)) (node (lf 12013887651) (lf 8486313007608072929308) (lf 12013887651) (lf 12013887651)) (node (lf 130305886822541) (lf 8486529196882861523002) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870067985174806694) (lf 1103512761596231716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 1008889888475185176) (lf 8560289137286418513952) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 12080021548) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 9150639019429028773972) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007699) (lf 5534653800828964536328) (lf 1007699) (lf 1007699))) (node (node (lf 117110136283269) (lf 1035951068658057312) (lf 117110136283269) (lf 117110136283269)) (node (lf 17248542881) (lf 1053941275965177908) (lf 17248542881) (lf 17248542881)) (node (lf 136904298930329) (lf 1117019159479058534) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056429) (lf 7674701293364533772296) (lf 2056429) (lf 2056429))) (node (node (lf 981886983818403986) (lf 8264979098121896673304) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14027382921) (lf 1116994970222805046) (lf 14027382921) (lf 14027382921)) (node (lf 9445746397715736690848) (lf 1130514567077117972) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195173) (lf 7969885229540465754124) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3539301) (lf 8191291199919214952470) (lf 1335443)) (node (lf 10846928735012479320070) (lf 8412553052910864777244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 9150539935839179931724) (lf 7449731143) (lf 7449731143)) (node (lf 16712016101) (lf 1130512369530224682) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370723245044590002182) (lf 136348502523948) (lf 7969903258232626429990) (lf 81605370723245044590002182)) (node (lf 134152566751380) (lf 102262098051116) (lf 134152566751380) (lf 134152566751380)) (node (lf 65426780905495) (lf 9150611998930776129622) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056403) (lf 5682272789415183171592) (lf 2056403) (lf 2056403))) (node (node (lf 117657945956486) (lf 136348502524016) (lf 117657945956486) (lf 117657945956486)) (node (lf 15235375299) (lf 918833287546896436) (lf 15235375299) (lf 15235375299)) (node (lf 9224362949183415074970) (lf 1130485978969063432) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 8781559980984648679432) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 954846691403137048) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476048404616) (lf 1117009263874179126) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15772442819) (lf 1130512368188047382) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 8560145015501272629268) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 7674737332057157451802) (lf 10000375941)) (node (lf 58826892337187) (lf 8265105201110486532124) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396716465226540220432) (lf 1035940071998275660) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9224444023324234498218) (lf 1130512371275055172) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14161191059) (lf 116557292929078) (lf 8781650071668893925418) (lf 14161191059)) (node (lf 171531867422744) (lf 1008923970718318636) (lf 171531867422744) (lf 171531867422744)) (node (lf 1777753) (lf 8634112174264247173210) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 7674539163777948139528) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797321) (lf 954846689523761176) (lf 2214797321) (lf 2214797321)) (node (lf 125908377182403) (lf 8265123228703135580212) (lf 125908377182403) (lf 125908377182403)) (node (lf 105784551419033653416149022) (lf 1130517864806744072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260685) (lf 7231790286609372577804) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 9150593950447406153752) (lf 6375596055) (lf 6375596055)) (node (lf 129207314784459) (lf 1026943867054456886) (lf 129207314784459) (lf 129207314784459)) (node (lf 9003074085041039229124) (lf 1103472079396962336) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211591) (lf 6125039690877872898070) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 7674701306558673305632) (lf 9739988966106397196292)) (node (lf 11068316684945203691532) (lf 1053928082228723740) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134467) (lf 119860995244116) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994831) (lf 1130531063375659082) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 83418980732527781374738436) (lf 1117004866834595916) (lf 8191327257303536304202) (lf 83418980732527781374738436)) (node (lf 1126002723126591642) (lf 1117019159478976556) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762043093) (lf 9150639026026098540640) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445854497302812360920) (lf 7305649318299359805448) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972865490711117960) (lf 9150395792063801491480) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12027736550504854511622) (lf 126455917625396) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 53332689952801) (lf 1130496974353940492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 8559964867118130970636) (lf 3162395) (lf 3162395))) (node (node (lf 123156108116120) (lf 810733698323677212) (lf 123156108116120) (lf 123156108116120)) (node (lf 1495239061920104516) (lf 1117021358502264886) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 108203214782563847118798918) (lf 1103512761327796256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 7231871356900223533078) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 7674728322658879438870) (lf 548875)) (node (lf 29140078338083) (lf 837755296490635292) (lf 29140078338083) (lf 29140078338083)) (node (lf 8707854109071898132620) (lf 125356808634426) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642343) (lf 1130507971215212582) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10470137988) (lf 1116976279532273688) (lf 7674611236765148987428) (lf 10470137988)) (node (lf 1482805) (lf 119852807667756) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 136353669906516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 679987) (lf 7674476113383164837896) (lf 679987) (lf 679987))) (node (node (lf 7822230218758660702340) (lf 125351842578439) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4765294659) (lf 7527109350565335220276) (lf 4765294659) (lf 4765294659)) (node (lf 52232909905947) (lf 15704391786) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105565) (lf 7674728314962298044424) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236557) (lf 102264782405656) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335813) (lf 1026932871938015286) (lf 14564335813) (lf 14564335813)) (node (lf 7181475939) (lf 1044916485665652756) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 8191327223218675843084) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3342697) (lf 8560262110191096102934) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 9150422815860589019164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 9150548943038434689100) (lf 14966989007) (lf 14966989007)) (node (lf 61030076801099) (lf 1130517867088445482) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731789) (lf 954862086109429812) (lf 8560289140584953397286) (lf 2214731789)) (node (lf 3691405335) (lf 981896874993221676) (lf 3691405335) (lf 3691405335)) (node (lf 135804653084887) (lf 126458199326806) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 6272568599774962565128) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 6641530511643681980440) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021443) (lf 8265096207105371308084) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853197) (lf 1130491476527284232) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 8191327221019652587528) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084564) (lf 8412679151501408124952) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 1026938369496236086) (lf 1663051) (lf 1663051)) (node (lf 57731139264581) (lf 1130525562327777302) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309881) (lf 5903651740395191353366) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 8781650062872800903194) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 8634058096983858167836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101206735) (lf 9150639015030982262860) (lf 15101206735) (lf 15101206735)) (node (lf 15906726117) (lf 1103496271203270726) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013756563) (lf 128651921014838) (lf 8560289153779092930622) (lf 12013756563)) (node (lf 33539064487979) (lf 1117012562409111596) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769431) (lf 1117012562409291866) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 6272613635771236352008) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054144109948558278664) (lf 1053925882802307096) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 15369674949) (lf 119858847760436) (lf 15369674949) (lf 15369674949)) (node (lf 123710025195735) (lf 1130525561388253192) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 7969660049559096819724) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777241) (lf 1026904285441196056) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314768067) (lf 1117015860944044086) (lf 129207314768067) (lf 129207314768067)) (node (lf 9003074085041038983332) (lf 1130507970812559392) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 7453205264187376533526) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188963496839159814) (lf 3441021) (lf 7674728328156437577760) (lf 1188963496839159814)) (node (lf 7449468971) (lf 10469900316) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 9150593983432754987092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040902862) (lf 1130525566220091472) (lf 16040902862) (lf 16040902862))) (node (node (lf 99516339626131) (lf 1035944471588290644) (lf 8560289163674697580624) (lf 99516339626131)) (node (lf 4094074925) (lf 15704342572) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509721) (lf 136354475212896) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153058410180968664) (lf 7010510420318724866056) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 50031738740763) (lf 954846689523843096) (lf 50031738740763) (lf 50031738740763)) (node (lf 15503777987) (lf 1116991671688364084) (lf 15503777987) (lf 15503777987)) (node (lf 1585320401457250336) (lf 1130514566540247052) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293467) (lf 7010483400919983849484) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 1026906483658686492) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 16643981366) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143526599) (lf 1130507971080994852) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 7969741119849947774998) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 7674737329858134196246) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 1008892084880850972) (lf 12148056227) (lf 12148056227)) (node (lf 5436465227) (lf 128655343566906) (lf 5436465227) (lf 5436465227)) (node (lf 1621361844068098150) (lf 1130517866820010022) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 112160656171140) (lf 954848891969896476) (lf 8781695104366632828964) (lf 112160656171140)) (node (lf 33538661834789) (lf 7516635180) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232775720983) (lf 119861129461846) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 5682263782215928414216) (lf 2007267) (lf 2007267))) (node (node (lf 47832447000599) (lf 15301927012) (lf 47832447000599) (lf 47832447000599)) (node (lf 6644359235) (lf 8486340042399976734772) (lf 6644359235) (lf 6644359235)) (node (lf 12765696389844703002650) (lf 137999045009434) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153058959936815324) (lf 7674737322161552801800) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 18143888187405) (lf 918817894384107544) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564237449) (lf 1117004865827602486) (lf 14564237449) (lf 14564237449)) (node (lf 7181459491) (lf 720658412006014998) (lf 7181459491) (lf 7181459491)) (node (lf 3260715) (lf 5903633724897170210836) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 7305631313796454940698) (lf 4630585349)) (node (lf 11208532105) (lf 9150503880653881835548) (lf 11208532105) (lf 11208532105)) (node (lf 16040714443) (lf 1008918474234003532) (lf 16040714443) (lf 16040714443)) (node (lf 13355992209000575549482) (lf 1130534359763107882) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 5436088337) (lf 98963563118603) (lf 7674737340853250474026) (lf 5436088337)) (node (lf 34638307581975) (lf 963886874261880876) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 1117010363386036310) (lf 122609976631447) (lf 122609976631447)) (node (lf 958565) (lf 7453160220494521352200) (lf 958565) (lf 958565))) (node (node (lf 48930482233367) (lf 8412417942723020161048) (lf 48930482233367) (lf 48930482233367)) (node (lf 11953868503918561476612) (lf 9150539922645040398388) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101304989) (lf 1130494775062216712) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 8781695088973470040072) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 9150548914451132366872) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 1117010363385823286) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13134604255219359170628) (lf 1130494776270176282) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3244351) (lf 7305604289999667413014) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 3252619) (lf 7305658338692754096160) (lf 188423)) (node (lf 15704875170) (lf 123155772080156) (lf 15704875170) (lf 15704875170)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1130525565549002822) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 136348502523958) (lf 8781695121958818873412) (lf 46731190509587)) (node (lf 34638576050203) (lf 15033172012) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 8634103170363527299168) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 7453205256490795139080) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929289) (lf 7822230218754297856024) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111747289221) (lf 9150593965840568942644) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008928926708973774) (lf 1130534357481406472) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227925) (lf 5903633720499123699724) (lf 3227925) (lf 3227925))) (node (node (lf 10625756950164884652056) (lf 9150620972045170425880) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1053962173398221003) (lf 125351842578486) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61029942616135) (lf 1103492970118201376) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260747) (lf 8560009908611962896406) (lf 3260747) (lf 3260747)))) (node (node (node (lf 221195) (lf 3383707) (lf 8560181050895361425440) (lf 221195)) (node (lf 11142328850567594852390) (lf 918833285130780716) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12544308436063486623764) (lf 1026937270790029396) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 202317723713640) (lf 1103503968992739416) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 99516339658901) (lf 1008923973335646294) (lf 8781695136252470034526) (lf 99516339658901)) (node (lf 1564735) (lf 837768490630168628) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 1053967664647323748) (lf 15101272277) (lf 15101272277)) (node (lf 1007675) (lf 7674593206973476683784) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897410068490) (lf 1026904284635512856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127008023044291) (lf 954865381221548086) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179297) (lf 999876091345354764) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522845) (lf 8191075021639542636556) (lf 3522845) (lf 3522845))) (node (node (lf 6644129827) (lf 1116978477548273692) (lf 6644129827) (lf 6644129827)) (node (lf 130305886871749) (lf 9150539925943575281722) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805726941351) (lf 1130514568150859812) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539285) (lf 7231889371298733047830) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 7674755344256643710998) (lf 1597573)) (node (lf 15369412773) (lf 85769423601692) (lf 15369412773) (lf 15369412773)) (node (lf 5302214727) (lf 7896161338824648720460) (lf 5302214727) (lf 5302214727)) (node (lf 16712016103) (lf 1130531060959739942) (lf 16712016103) (lf 16712016103))) (node (node (lf 385035) (lf 9060139052) (lf 8191210143922015158310) (lf 385035)) (node (lf 33538661720085) (lf 954865381221548076) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 9150593984532266614870) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 7305577260705321746440) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 15436144742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 102266661453876) (lf 15235326147) (lf 15235326147)) (node (lf 122610245001371) (lf 138001460928574) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 8781541966586139164680) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799912972) (lf 8265096191712208519192) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15638077577) (lf 1026937269984591926) (lf 15638077577) (lf 15638077577)) (node (lf 15369789603) (lf 1130494776001740822) (lf 15369789603) (lf 15369789603)) (node (lf 3408175) (lf 8191029990041315360788) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 8781370839695903424538) (lf 4630683653)) (node (lf 1908901) (lf 8634031075386093895708) (lf 1908901) (lf 1908901)) (node (lf 8781650092566125297862) (lf 1026932872743518284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307900334251) (lf 1130522266477199422) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1812127763) (lf 12080021515) (lf 8781587021274110623786) (lf 1812127763)) (node (lf 8120606745) (lf 116555749425196) (lf 8120606745) (lf 8120606745)) (node (lf 8191327264458147414166) (lf 8634085152666482901082) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007269) (lf 8559964864919107715080) (lf 2007269) (lf 2007269))) (node (node (lf 18143619751945) (lf 810731499300421656) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295802051) (lf 8634040095779488186420) (lf 14295802051) (lf 14295802051)) (node (lf 8265136760400524181660) (lf 1103490769484300296) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 119856968712216) (lf 2080595991) (lf 2080595991)) (node (lf 120410416455883) (lf 1053962166686400566) (lf 120410416455883) (lf 120410416455883)) (node (lf 13134604255219358924836) (lf 1130514567479771162) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3547567) (lf 8191048005539336503318) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3449251) (lf 8781397864592202580000) (lf 1237127)) (node (lf 33538124898341) (lf 9150611967044938924060) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698586323) (lf 963886876006727764) (lf 14698586323) (lf 14698586323)) (node (lf 13503521126143666995278) (lf 1103500669518282826) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46732801155093) (lf 1035930177937129530) (lf 8560289158177139441734) (lf 46732801155093)) (node (lf 105015911276699) (lf 1117018059967332396) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987498008) (lf 8634112177562782056544) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121032793) (lf 8560009900915381501960) (lf 8121032793) (lf 8121032793))) (node (node (lf 720660063086346376) (lf 8412526029114077249560) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 9150611980239078457396) (lf 1630279) (lf 1630279)) (node (lf 122610177982670) (lf 1130484879725854732) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277079) (lf 7305586270103599759372) (lf 3277079) (lf 3277079))) (node (node (lf 10805813401) (lf 128653061865496) (lf 10805813401) (lf 10805813401)) (node (lf 44535388921925) (lf 126451354222646) (lf 44535388921925) (lf 44535388921925)) (node (lf 56631493189671) (lf 1130522264463933472) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440973) (lf 7453223278585886048278) (lf 3440973) (lf 3440973)))) (node (node (node (lf 24740152582149) (lf 83571943850008) (lf 8781559994178788212768) (lf 24740152582149)) (node (lf 3959873587) (lf 1026919677798285356) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 1035944470044786772) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007735) (lf 1103512765488545886) (lf 1007735) (lf 1007735))) (node (node (lf 117110136316053) (lf 1117010364392734806) (lf 117110136316053) (lf 117110136316053)) (node (lf 11732412989545260630046) (lf 981883680853508148) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14564368537) (lf 15301738596) (lf 14564368537) (lf 14564368537)) (node (lf 1007677) (lf 7674611221371986198536) (lf 1007677) (lf 1007677))) (node (node (lf 120409073868947) (lf 1116976278525100056) (lf 120409073868947) (lf 120409073868947)) (node (lf 15637995717) (lf 1026922976333217846) (lf 15637995717) (lf 15637995717)) (node (lf 9445746397716005191888) (lf 1130494775867523092) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277089) (lf 7969741114352389636108) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 7527082315773431414812) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 119859250413626) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394278) (lf 972867687720615972) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 7305766419586253045782) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 8560145016600784257046) (lf 548869)) (node (lf 15235113123) (lf 810733702350274588) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132676) (lf 8634103149472806371386) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 1130534359360454692) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 1026904286984699928) (lf 8781695102167609573408) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 102258474139692) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 128657088397396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007667) (lf 6124949611188743929864) (lf 1007667) (lf 1007667))) (node (node (lf 6641530511650192507012) (lf 1117015861950873696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2105505) (lf 98963563135028) (lf 2105505) (lf 2105505)) (node (lf 16711884953) (lf 15435956326) (lf 16711884953) (lf 16711884953)) (node (lf 2056413) (lf 7969849198544423469064) (lf 2056413) (lf 2056413))) (node (node (lf 119859250946194) (lf 8412553050711841521688) (lf 119859250946194) (lf 119859250946194)) (node (lf 15638143175) (lf 12482723894) (lf 15638143175) (lf 15638143175)) (node (lf 9445746396616225063072) (lf 1130517865612050452) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260709) (lf 8560199054298754662412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3457383) (lf 8560226081394077073430) (lf 1597587)) (node (lf 10847144907794593103878) (lf 8486340029205837201436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 116561923440716) (lf 7449862223) (lf 7449862223)) (node (lf 1908965) (lf 1130514568553513002) (lf 1908965) (lf 1908965))) (node (node (lf 1695879) (lf 1105964) (lf 8560226090190170095654) (lf 1695879)) (node (lf 1098977826827436180) (lf 1116994970222805036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 125358687682646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 5903633718300100444168) (lf 2056371) (lf 2056371))) (node (node (lf 117657878806662) (lf 1106032) (lf 117657878806662) (lf 117657878806662)) (node (lf 8338874188302428700867) (lf 9150503893848021368884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224371956382669815962) (lf 1130488177992351752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 8191291192222633558024) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 9150539907251877609496) (lf 121506840682645) (lf 121506840682645)) (node (lf 1044953874094915720) (lf 14227767350) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15772442787) (lf 1130514567211335702) (lf 15772442787) (lf 15772442787)) (node (lf 3178809) (lf 7674755343157132083220) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 7969885237237047148570) (lf 11074117765)) (node (lf 58827831877675) (lf 8412679153700431380508) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078771728) (lf 9150621000632472748108) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224444023324234301610) (lf 1103503967650562116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403111059) (lf 117656804573238) (lf 8781695107665167712298) (lf 10403111059)) (node (lf 1531963) (lf 1026938369496236076) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 126458467762266) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 7969687068957837836296) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233353) (lf 963853888912719896) (lf 48930482233353) (lf 48930482233353)) (node (lf 14295867589) (lf 8634058110177997701172) (lf 14295867589) (lf 14295867589)) (node (lf 12913153249393756454942) (lf 1103500665089097736) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 123155503644696) (lf 6375858207) (lf 6375858207)) (node (lf 120410416439491) (lf 1035951066443415606) (lf 120410416439491) (lf 120410416439491)) (node (lf 9003074085041039229092) (lf 1103473178908606496) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 7010483406417541988374) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 3375485) (lf 8560145022098342395936) (lf 9739988966106397196292)) (node (lf 1351112876580175884) (lf 9150638988642703196188) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14430134419) (lf 8412724220483030745172) (lf 14430134419) (lf 14430134419)) (node (lf 16040935654) (lf 1130534361910591562) (lf 16040935654) (lf 16040935654))) (node (node (lf 86321931657363) (lf 963886877550231636) (lf 8781623067663315697738) (lf 86321931657363)) (node (lf 4094124085) (lf 15435874348) (lf 4094124085) (lf 4094124085)) (node (lf 119311441764505) (lf 128657893703776) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153058410315284712) (lf 7674584199774221926408) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 1053941276368257076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332287299617) (lf 1130507969470382092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 8781325796003048243212) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 85765531205660) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104460) (lf 15704342582) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407277777095) (lf 1130534359092019232) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 7305658333195195957270) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 7969876227838769135638) (lf 286739)) (node (lf 55528894341157) (lf 918820090991263772) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 8634112156672061128762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642341) (lf 1130512369261789222) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112160656171140) (lf 10201653272) (lf 8191327236412815376420) (lf 112160656171140)) (node (lf 4094074931) (lf 123151745204268) (lf 4094074931) (lf 4094074931)) (node (lf 9003002018649834291348) (lf 8634058128869695373398) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111830139851395718072385586) (lf 7969624018563054534664) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957683957892) (lf 125353386180708) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5033730115) (lf 7896044232040197341236) (lf 5033730115) (lf 5033730115)) (node (lf 52232909840411) (lf 136355146301546) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 8560172030501967134728) (lf 2007277) (lf 2007277))) (node (node (lf 33537319477275) (lf 7822338305145354944536) (lf 33537319477275) (lf 33537319477275)) (node (lf 15638077637) (lf 1035940071326974006) (lf 15638077637) (lf 15638077637)) (node (lf 7181492323) (lf 1130534358286712852) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 8560262104693537964044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3359083) (lf 8560289131788860375062) (lf 872488965)) (node (lf 15503515811) (lf 102265050841116) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 117661435084876) (lf 16040730831) (lf 16040730831)) (node (lf 61030076801067) (lf 1130522265135022122) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5435957261) (lf 1035926879402246196) (lf 8781650069469870669862) (lf 5435957261)) (node (lf 4228309031) (lf 112157702848556) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881943) (lf 1053959968065929302) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 7010438362724686807048) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 702645108377616408) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 8412670159695316156468) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853149) (lf 1103472077786349576) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 8560262102494514708488) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084556) (lf 8486466127796380549144) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979623499) (lf 1035945568885194806) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731139264549) (lf 1044917585177280534) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359035) (lf 6272586621870053474326) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 7305649331493499338784) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 981870488190664732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206733) (lf 128656551526476) (lf 15101206733) (lf 15101206733)) (node (lf 15906726093) (lf 1130517868967493702) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161240211) (lf 7516635143) (lf 8781650082664010203198) (lf 14161240211)) (node (lf 33539064422427) (lf 14630469676) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348761) (lf 14630649946) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986667575) (lf 7010483398720960593928) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954929301) (lf 83570400264216) (lf 88520954929301) (lf 88520954929301)) (node (lf 14295801989) (lf 8412724202890844700724) (lf 14295801989) (lf 14295801989)) (node (lf 123710025195727) (lf 1130531058946473992) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 8191020978444014092300) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777233) (lf 9150611964845915668504) (lf 53328528777233) (lf 53328528777233)) (node (lf 8634058124478226456770) (lf 15033172022) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1892455) (lf 1103489671583268896) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 7674566193072293806102) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122437) (lf 3473789) (lf 8560172043696106668064) (lf 1122437)) (node (lf 4228243495) (lf 136349911810076) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 123159530176596) (lf 1744981) (lf 1744981)) (node (lf 131407344877774) (lf 1130531063778312272) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108525670547) (lf 116557293158484) (lf 8560289168072744091736) (lf 117108525670547)) (node (lf 4094074909) (lf 136347495825452) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 1035953266137808996) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 7231871349203642138632) (lf 2056315) (lf 2056315))) (node (node (lf 85231410240267290920763402) (lf 963853888912801816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14430101703) (lf 12080513076) (lf 14430101703) (lf 14430101703)) (node (lf 12986944728738332016672) (lf 936825696562053132) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326235) (lf 7305631306099873546252) (lf 3326235) (lf 3326235))) (node (node (lf 3422871587) (lf 1035913683047645212) (lf 3422871587) (lf 3422871587)) (node (lf 121510062301387) (lf 8043699252721969889338) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143526567) (lf 1103489671851704356) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 8191102048734865047574) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 7969885235038023893014) (lf 1106053)) (node (lf 15369281699) (lf 1026906483658768412) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 1116994970223247418) (lf 5436465223) (lf 5436465223)) (node (lf 136904835916005) (lf 1130522264866586662) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 253969) (lf 963856091224653852) (lf 7674611237864660615206) (lf 253969)) (node (lf 4094074917) (lf 136347495350316) (lf 4094074917) (lf 4094074917)) (node (lf 48934106488855) (lf 8412724221582542372950) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 5903624711100845686792) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 1053968765702455398) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13356277955) (lf 8633913994989921583156) (lf 13356277955) (lf 13356277955)) (node (lf 12765696388194831515674) (lf 137999447662624) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249018081) (lf 7969885227341442498568) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478020867438799962132) (lf 9150503878454858579992) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15637979273) (lf 13690830902) (lf 15637979273) (lf 15637979273)) (node (lf 15504023779) (lf 1130491477466808342) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 7010438369321756573716) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 7453205266386399789082) (lf 1409392645)) (node (lf 1368201) (lf 7896161312436369653788) (lf 1368201) (lf 1368201)) (node (lf 14966972615) (lf 9150593979034708475980) (lf 14966972615) (lf 14966972615)) (node (lf 13355992207350703931434) (lf 1130512370872401982) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1204243) (lf 1116991672695062580) (lf 7674755355251759988778) (lf 1204243)) (node (lf 3691421721) (lf 1008922871206674476) (lf 3691421721) (lf 3691421721)) (node (lf 122609976533143) (lf 14362214486) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 7674521149379438624776) (lf 958549) (lf 958549))) (node (node (lf 1677910025) (lf 702645112269930520) (lf 1677910025) (lf 1677910025)) (node (lf 11953940561512599404548) (lf 116560312827956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 14832804045) (lf 1130496974085505032) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 5534689831825006821388) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 117657945423896) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 14362001462) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13134604255219359170596) (lf 1130496975293464602) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3277119) (lf 7453178242589612261398) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 3375481) (lf 7453232291282698944544) (lf 319495)) (node (lf 15704998059) (lf 8486529180390187106332) (lf 15704998059) (lf 15704998059)) (node (lf 6107603027) (lf 8412679184486756958292) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929895) (lf 1130531063107223622) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801122323) (lf 442375) (lf 7674755370644922777670) (lf 46732801122323)) (node (lf 32439015923739) (lf 1035953265466703916) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 1026943867859796064) (lf 66526426865689) (lf 66526426865689)) (node (lf 136356019618006) (lf 7674566185375712411656) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 119307817394327) (lf 7896017195049270280216) (lf 119307817394327) (lf 119307817394327)) (node (lf 125907840311429) (lf 123157382692916) (lf 125907840311429) (lf 125907840311429)) (node (lf 123160269373654) (lf 666609718516678668) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277077) (lf 6124994649384040972300) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164884652048) (lf 126454038577176) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1053962173263995074) (lf 1117018059967332406) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61029942616103) (lf 1130514567882424352) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 8781370837496880168982) (lf 3342667) (lf 3342667)))) (node (node (node (lf 352267) (lf 702645113813434392) (lf 8781541979780278698016) (lf 352267)) (node (lf 1466419) (lf 954862082686615596) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 9150611997831264501844) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 202317723713616) (lf 1130525566756962392) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 117108525703317) (lf 1026938371845161046) (lf 117108525703317) (lf 117108525703317)) (node (lf 11732412989545260630046) (lf 918833285130797108) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930389) (lf 9150639028225121796196) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056427) (lf 8191102041038283653128) (lf 2056427) (lf 2056427))) (node (node (lf 102814874558611) (lf 1035911484024471576) (lf 102814874558611) (lf 102814874558611)) (node (lf 8486466157489704943750) (lf 963872580610506806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025113761) (lf 1130525561656688652) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 8560009903114404757516) (lf 3178785) (lf 3178785))) (node (node (lf 87650737709102135901454371) (lf 10469343260) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 112713566560397) (lf 8486484160886587736122) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407143297191) (lf 1103496268921569316) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 7305676347593705472022) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 7969903249436533407766) (lf 1204359)) (node (lf 15369281669) (lf 1116978477548355612) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 8412670172889455689804) (lf 6375989323) (lf 6375989323)) (node (lf 16712016103) (lf 1130534359494672422) (lf 16712016103) (lf 16712016103))) (node (node (lf 385031) (lf 116557292929068) (lf 8560145025396877279270) (lf 385031)) (node (lf 93091568025196665124454420) (lf 1026922976333217836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65427317907527) (lf 123159664394326) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023635) (lf 7674512142180183867400) (lf 2023635) (lf 2023635))) (node (node (lf 118207768879251) (lf 15435874315) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624729795) (lf 7896125296833490157620) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956933029675210) (lf 1130480481410842632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 7674755336560062316552) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 8412670144302153367576) (lf 88521223397525) (lf 88521223397525)) (node (lf 15638143113) (lf 1035944469373550646) (lf 15638143113) (lf 15638143113)) (node (lf 15772475619) (lf 1130496975025029142) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 8559964871516177481748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 8191120065332397817882) (lf 4630814725)) (node (lf 1908873) (lf 954848890426392604) (lf 1908873) (lf 1908873)) (node (lf 1712209) (lf 9150611993433217990732) (lf 1712209) (lf 1712209)) (node (lf 131407411765419) (lf 1130525565012131902) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10134659219) (lf 102258474139655) (lf 8191327239711350259754) (lf 10134659219)) (node (lf 171527438237720) (lf 1117009263874179116) (lf 171527438237720) (lf 171527438237720)) (node (lf 9076770979996205891734) (lf 123159932829786) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007253) (lf 8781325793804024987656) (lf 2007253) (lf 2007253))) (node (node (lf 2214797333) (lf 83566507950104) (lf 2214797333) (lf 2214797333)) (node (lf 15369543875) (lf 963869283820683316) (lf 15369543875) (lf 15369543875)) (node (lf 1826911) (lf 1130512367248523272) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 8486511163792654336024) (lf 4228112411) (lf 4228112411)) (node (lf 129206509478091) (lf 119854284357686) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307766132901) (lf 1130517866014703642) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178821) (lf 8559982887014198624278) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3473785) (lf 7674611234566125731872) (lf 1368199)) (node (lf 24741897609229) (lf 125354795368476) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 110620845065368920025317422) (lf 1130522267282505802) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190509573) (lf 1053944576446644282) (lf 8781650087062056714310) (lf 46731190509573)) (node (lf 105015911211163) (lf 15301640236) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987481624) (lf 1035951067114553440) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 13872496543863466164312) (lf 8781370829800298774536) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 972865490711134356) (lf 8486313005409049673752) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 56630687883331) (lf 125356405981236) (lf 56630687883331) (lf 56630687883331)) (node (lf 1843297) (lf 1130491476795719692) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 7453160222693544607756) (lf 3293463) (lf 3293463))) (node (node (lf 123705863938201) (lf 1116976278525575192) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921869) (lf 1117019159478976566) (lf 44535388921869) (lf 44535388921869)) (node (lf 65428391780423) (lf 1103503965234642976) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457357) (lf 8191093041535610290198) (lf 3457357) (lf 3457357)))) (node (node (node (lf 24740957888517) (lf 837753102634795032) (lf 8560226086891635212320) (lf 24740957888517)) (node (lf 3691405347) (lf 1035926877187244076) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 9150621005030519259220) (lf 117112149942421) (lf 117112149942421)) (node (lf 974947) (lf 1130534363252768862) (lf 974947) (lf 974947))) (node (node (lf 99516339626117) (lf 14362402902) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564858) (lf 1008905279020384308) (lf 1564858) (lf 1564858)) (node (lf 136903762026649) (lf 136354743648356) (lf 136903762026649) (lf 136903762026649)) (node (lf 958525) (lf 8560054936911655288840) (lf 958525) (lf 958525))) (node (node (lf 102265051635858) (lf 10200989720) (lf 102265051635858) (lf 102265051635858)) (node (lf 13356277897) (lf 1035930175722176566) (lf 13356277897) (lf 13356277897)) (node (lf 8302034753247350751392) (lf 1130496974890811412) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326241) (lf 7453250294686092181516) (lf 3326241) (lf 3326241))) (node (node (lf 11476983971) (lf 7822230220953321111580) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 8412724206189379584058) (lf 114912724033677) (lf 114912724033677)) (node (lf 8781695141208057757862) (lf 1103503965503078436) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227993) (lf 7453340372176197894166) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 8781505945485701529622) (lf 155659)) (node (lf 8338730055520019054755) (lf 9150395794262824747036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8117504253868195217548) (lf 1026922977138868282) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454243941) (lf 1130496976098770982) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017453136398098442) (lf 1035911486239457304) (lf 7010510435711887654948) (lf 81000834017453136398098442)) (node (lf 12550824099) (lf 116553870131244) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 1117009263874408532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811091) (lf 7231754255613330292744) (lf 811091) (lf 811091))) (node (node (lf 7822122132367603810436) (lf 15033491552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 17181425824) (lf 1116991671687888948) (lf 17181425824) (lf 17181425824)) (node (lf 9150593986187843240088) (lf 136354877866086) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2105589) (lf 8560145008904202862600) (lf 2105589) (lf 2105589))) (node (node (lf 1286173) (lf 8633913979596758794264) (lf 1286173) (lf 1286173)) (node (lf 14564253833) (lf 954875276826345526) (lf 14564253833) (lf 14564253833)) (node (lf 1859683) (lf 1103503964429336596) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 7969930265536739541004) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3228009) (lf 8781587010278994346006) (lf 1597603)) (node (lf 10847144912192639614982) (lf 8633913981795782049820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448523) (lf 8634040108973627719756) (lf 14027448523) (lf 14027448523)) (node (lf 2040041) (lf 936842188833816618) (lf 2040041) (lf 2040041))) (node (node (lf 1687686) (lf 98965106638900) (lf 8191327237512327004198) (lf 1687686)) (node (lf 134152566636692) (lf 12482723884) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511405016791359471638) (lf 1035945569556414550) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 6051207670890045292552) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 16644104312) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 112162266251316) (lf 1613893) (lf 1613893)) (node (lf 15101305051) (lf 1103469878763061256) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 8560226073697495678984) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 116558433779736) (lf 121506572181645) (lf 121506572181645)) (node (lf 1044953874766020744) (lf 981902372551442486) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 8634112179769926238370) (lf 1130517865746268182) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227961) (lf 8560262109091584475156) (lf 3227961) (lf 3227961)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 8560262112390119358490) (lf 13221601413)) (node (lf 58827831894059) (lf 963856089681149980) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448525) (lf 126457528238156) (lf 14027448525) (lf 14027448525)) (node (lf 9224435015574619766954) (lf 1130534361507938372) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013723795) (lf 125353386082358) (lf 7674737351848366751806) (lf 12013723795)) (node (lf 34638710399019) (lf 1117010363385823276) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426882133) (lf 9150639022727563657306) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 6051252706886319079432) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 1008889885857513496) (lf 5972959257) (lf 5972959257)) (node (lf 15369609413) (lf 981883682330198068) (lf 15369609413) (lf 15369609413)) (node (lf 12913153249393488019486) (lf 1130522262853320712) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 8486529178191163850776) (lf 1318945) (lf 1318945)) (node (lf 129206509461699) (lf 1053965465221333046) (lf 129206509461699) (lf 129206509461699)) (node (lf 9003056068993060733092) (lf 1130494776672829472) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260743) (lf 7231844335302459260950) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 8781505950983259668512) (lf 1188959098322862084)) (node (lf 3154468903) (lf 128653330300956) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 8486511196778003169364) (lf 14698569923) (lf 14698569923)) (node (lf 131407344877774) (lf 1130522267685158992) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 99516071190675) (lf 1008922873824018516) (lf 8560289160376162697290) (lf 99516071190675)) (node (lf 4094124077) (lf 128650377510956) (lf 4094124077) (lf 4094124077)) (node (lf 15101272279) (lf 1117015860944175200) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315284696) (lf 8781388844198808289288) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 32437673631771) (lf 837753097467379736) (lf 32437673631771) (lf 32437673631771)) (node (lf 13893165251) (lf 9150639001836842729524) (lf 13893165251) (lf 13893165251)) (node (lf 1585320401457315920) (lf 882782501033508876) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244315) (lf 6272586616372495335436) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 918820090991181852) (lf 2617548835) (lf 2617548835)) (node (lf 1495237412451287052) (lf 136347495825462) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407277777063) (lf 1103473179177041956) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 7453232285785140805654) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 8560172038198548529174) (lf 548883)) (node (lf 10773348927599370608674) (lf 954848888547098652) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8707854109071898083468) (lf 126456320278586) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1621357445551800420) (lf 1130514568285077542) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13691363460) (lf 810733703893778460) (lf 8560262117887677497380) (lf 13691363460)) (node (lf 3557187621) (lf 125351036895276) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 981902374027870294) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8559919828922833928200) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309060) (lf 125351842578443) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6644342851) (lf 8043618184630142189620) (lf 6644342851) (lf 6644342851)) (node (lf 50033349713947) (lf 16643981424) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007261) (lf 8781532959386884407304) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 8412634115505134338072) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027366537) (lf 1053954470104891446) (lf 14027366537) (lf 14027366537)) (node (lf 6913024035) (lf 1130488178931875862) (lf 6913024035) (lf 6913024035)) (node (lf 3326247) (lf 8560289126291302236172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 6125039693076896153626) (lf 1409359877)) (node (lf 126455045701766) (lf 8633995046589074866204) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893198023) (lf 9150566957436944203852) (lf 13893198023) (lf 13893198023)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 98963563118599) (lf 8781695105466144456742) (lf 2214731785)) (node (lf 4228309015) (lf 1117004865827602476) (lf 4228309015) (lf 4228309015)) (node (lf 119311441649815) (lf 9150639020528540401750) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 7231799291609604079624) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768329) (lf 6862891440528599253016) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412128261) (lf 8634031088580233429044) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305045) (lf 1130493675550572552) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 8560289124092278980616) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 8634040080386325397528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979639883) (lf 1053959967663112246) (lf 58829979639883) (lf 58829979639883)) (node (lf 55531981545509) (lf 1130534358420930582) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277117) (lf 7010456384819777716246) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3424627) (lf 7674584212968361459744) (lf 1105927)) (node (lf 129205167022243) (lf 119857237147676) (lf 129205167022243) (lf 129205167022243)) (node (lf 123159329751244) (lf 1117004865827897420) (lf 123159329751244) (lf 123159329751244)) (node (lf 15906676941) (lf 1130522267014070342) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 9060614198) (lf 8781695118660283990078) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 1026943867054456876) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882073) (lf 136354072559706) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 7231844327605877866504) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 1116976278525018136) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369543813) (lf 8634085131775761973300) (lf 15369543813) (lf 15369543813)) (node (lf 123710025162959) (lf 1103512759717183496) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 8559955859918876213260) (lf 3326223) (lf 3326223))) (node (node (lf 10625473221738958618640) (lf 125354526933016) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 981897982156300482) (lf 1035953265466703926) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61029942616163) (lf 1103490771094913056) (lf 61029942616163) (lf 61029942616163)) (node (lf 3195211) (lf 7969714098252183502870) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1253513) (lf 3506557) (lf 7453376406470775062560) (lf 1253513)) (node (lf 7449468967) (lf 98959670804524) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 8486529211176512684116) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913489) (lf 1103512764549021776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283283) (lf 1117009264881107028) (lf 8781650096957661364312) (lf 117110136283283)) (node (lf 4094009373) (lf 917548) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 9150621013826612281444) (lf 14564384921) (lf 14564384921)) (node (lf 1007723) (lf 7305658325498614562824) (lf 1007723) (lf 1007723))) (node (node (lf 85232590831888008332066826) (lf 981868287690719256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15503843527) (lf 136351522422836) (lf 15503843527) (lf 15503843527)) (node (lf 1585320401054597152) (lf 1130517865075179532) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440925) (lf 7453205258689818394636) (lf 3440925) (lf 3440925))) (node (node (lf 6644097059) (lf 1053928081825562652) (lf 6644097059) (lf 6644097059)) (node (lf 130306155323595) (lf 9150503897146556252218) (lf 130306155323595) (lf 130306155323595)) (node (lf 127008828350631) (lf 1103490771363348516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473749) (lf 8560036930209727168534) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 8191246163922941165590) (lf 1204357)) (node (lf 125906229436579) (lf 1035913683047727132) (lf 125906229436579) (lf 125906229436579)) (node (lf 6376005711) (lf 12483166266) (lf 6376005711) (lf 6376005711)) (node (lf 15638257893) (lf 1103503965637296166) (lf 15638257893) (lf 15638257893))) (node (node (lf 385041) (lf 1116978478555529244) (lf 7305766428382346068006) (lf 385041)) (node (lf 4094074901) (lf 442412) (lf 4094074901) (lf 4094074901)) (node (lf 52232641470535) (lf 8634085150467459645526) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007219) (lf 6051198663690790535176) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 126452897808486) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624713411) (lf 837768494254080052) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066955) (lf 137999850315814) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 8191246156226359771144) (lf 2105593) (lf 2105593))) (node (node (lf 10478020867438799962124) (lf 112160387203096) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15638143185) (lf 963886874261880886) (lf 15638143185) (lf 15638143185)) (node (lf 15772459235) (lf 1103472078725873686) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 7674521155976508391444) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3260783) (lf 7674566195271317061658) (lf 2483134469)) (node (lf 1908903) (lf 8265096193911231774748) (lf 1908903) (lf 1908903)) (node (lf 16040714439) (lf 123158993305676) (lf 16040714439) (lf 16040714439)) (node (lf 131407546245323) (lf 1130514569895690302) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1543675923) (lf 12080021511) (lf 8191291210914331230250) (lf 1543675923)) (node (lf 8120623157) (lf 1026937269984591916) (lf 8120623157) (lf 8120623157)) (node (lf 135804653068439) (lf 136353804124246) (lf 135804653068439) (lf 135804653068439)) (node (lf 958517) (lf 7969669054559328321544) (lf 958517) (lf 958517))) (node (node (lf 48929945346057) (lf 9150287705672744402968) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953940565911115702276) (lf 8265105214304626065460) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 14832803997) (lf 1130507969201946632) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 8634058094784834912280) (lf 4228128799) (lf 4228128799)) (node (lf 99740291233317385788735498) (lf 1008926169741606966) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 107598678058756990325784612) (lf 1130507970409906202) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309887) (lf 7674539171474529533974) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 3408249) (lf 7674593220167616217120) (lf 581639)) (node (lf 128655344099490) (lf 8634103132980131954716) (lf 128655344099490) (lf 128655344099490)) (node (lf 6107619411) (lf 8486466160781729382484) (lf 6107619411) (lf 6107619411)) (node (lf 62129856897071) (lf 1130534361642156102) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29139004497941) (lf 1105974) (lf 7969903275824812474438) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 1053967664244621356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769369) (lf 9150612004428334268512) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 7969714090555602108424) (lf 2039929) (lf 2039929))) (node (node (lf 119307280507017) (lf 8043591147639215128600) (lf 119307280507017) (lf 119307280507017)) (node (lf 125908377182341) (lf 8486529193584326639668) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269373646) (lf 1103463281961631756) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162391) (lf 7010438364923710062604) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884619280) (lf 1053925883205468184) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1053962173398212802) (lf 15301640246) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 57731273252903) (lf 1103496268653133856) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375437) (lf 6125057705276382412822) (lf 3375437) (lf 3375437)))) (node (node (node (lf 614411) (lf 83571943768088) (lf 7674755349754201849888) (lf 614411)) (node (lf 3691421747) (lf 963869282075574316) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 125358553464916) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 202317723664464) (lf 1130534362850115672) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 99516071190661) (lf 1035945571099918422) (lf 99516071190661) (lf 99516071190661)) (node (lf 1432179320012783646) (lf 954862082686631988) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123709622493337) (lf 128658162139236) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056411) (lf 8560036922513145774088) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 1053925882802389016) (lf 120407060603027) (lf 120407060603027)) (node (lf 14027382981) (lf 981886979388424246) (lf 14027382981) (lf 14027382981)) (node (lf 123709890961569) (lf 1044912087619141644) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211553) (lf 8781370831999322030092) (lf 3211553) (lf 3211553))) (node (node (lf 11476967587) (lf 810733698457960476) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871693) (lf 8634058113476532584506) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805189808295) (lf 936838890701586468) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408215) (lf 7674611229068567592982) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 8560199059796312801302) (lf 1335431)) (node (lf 125906229436549) (lf 10469425180) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 8634031101774372962380) (lf 7449731147) (lf 7449731147)) (node (lf 1908967) (lf 1130507971483648042) (lf 1908967) (lf 1908967))) (node (node (lf 385055) (lf 117656804573228) (lf 8191246172719034187814) (lf 385055)) (node (lf 99517816152213) (lf 1035930175722176556) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 8634103164865969160278) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 7969660047360073564168) (lf 2023603) (lf 2023603))) (node (node (lf 83573018345606) (lf 128650377510923) (lf 83573018345606) (lf 83573018345606)) (node (lf 15235342531) (lf 8265060178308352278580) (lf 15235342531) (lf 15235342531)) (node (lf 9224371956933029675162) (lf 1130484879457419272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 7969903241739952013320) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 8486457120597125791768) (lf 88521223397517) (lf 88521223397517)) (node (lf 1044953874766020804) (lf 1053958868151468086) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15504007363) (lf 1103486372377247766) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 7969687075554907602964) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 8191210137324945391642) (lf 9463472261)) (node (lf 127554490237064) (lf 9150539909450900865052) (lf 127554490237064) (lf 127554490237064)) (node (lf 62128917192781) (lf 125358016593996) (lf 62128917192781) (lf 62128917192781)) (node (lf 129207851638955) (lf 1130531062570352702) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403094675) (lf 102263641554998) (lf 8560262121186212380714) (lf 10403094675)) (node (lf 171531867439156) (lf 14227767340) (lf 171531867439156) (lf 171531867439156)) (node (lf 9076798002144061472918) (lf 1026940569324912730) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 5903651732698609958920) (lf 2007221) (lf 2007221))) (node (node (lf 1677893641) (lf 837753097467297816) (lf 1677893641) (lf 1677893641)) (node (lf 117111747289283) (lf 9150548929844295155764) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690034775) (lf 1130514566271811592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 8634085116382599184408) (lf 6375596059) (lf 6375596059)) (node (lf 120410282221763) (lf 1117012562409111606) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108474179749) (lf 1130525562596212762) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 8781343815899115896854) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3506553) (lf 7305766425083811184672) (lf 1630343)) (node (lf 33538124898317) (lf 1035913683719208988) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143398363182) (lf 1103503968053215306) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46732801187861) (lf 1116994971229945914) (lf 7969930299621600002122) (lf 46732801187861)) (node (lf 1126004372998078634) (lf 1053968763756265516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709622509781) (lf 9150621011627589025888) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775456473) (lf 6125057697579801018376) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972861642219094152) (lf 8633886957998994522136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12027664488512300269574) (lf 1035926877858742324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 53332690018385) (lf 1103472078054785036) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490073) (lf 7674521151578461880332) (lf 3490073) (lf 3490073))) (node (node (lf 15100813469) (lf 10201464856) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 15435874358) (lf 42336231399437) (lf 42336231399437)) (node (lf 61029808136231) (lf 1130525562998865952) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 6272640665065582018582) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42334217805837) (lf 954846692946640920) (lf 8781587015776552484896) (lf 42334217805837)) (node (lf 3691405331) (lf 98963563118636) (lf 3691405331) (lf 3691405331)) (node (lf 121510599237781) (lf 126458065109076) (lf 121510599237781) (lf 121510599237781)) (node (lf 974931) (lf 1130534363923857512) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 1053962168632688730) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564833) (lf 1026919677798301748) (lf 1564833) (lf 1564833)) (node (lf 16711950553) (lf 1053968764158951526) (lf 16711950553) (lf 16711950553)) (node (lf 208915397509180) (lf 8781415865796572561416) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 119857237680274) (lf 7822257240352062128152) (lf 119857237680274) (lf 119857237680274)) (node (lf 14564335815) (lf 1053944574500094006) (lf 14564335815) (lf 14564335815)) (node (lf 9445746397716005191840) (lf 1130507970007253012) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424547) (lf 7674611223571009454092) (lf 3424547) (lf 3424547))) (node (node (lf 12013854883) (lf 8264952078723155656732) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 9150593969139103825978) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076843046387410583718) (lf 1130525563267301412) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277145) (lf 7674701301061115166742) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p35901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49563178cc8a4a70b4c17b525190a61ecc17c484d90d22134346524b80a2492a927c2d305e9462e8c5806aa49b123c2ae8554a49700c403147cb9c661f2c702524980a20192336c5f50cd9491e3bb81cea48b01440198064a48709c4719519f8ac611123c6c0512396203c3c68223001a000c8cf51cb80a21ce43ae91caa30b10948c2524190721ed291fd1c50ecd1f2e0fb923a8ed706f4039876a8f6f1ee43e5476b85ea05b43db880f0ed548f63a380a2a4771bd437c82569bb747fc0e74da99bb636a2913c6a10d321bd49135239a3fa1d0291bc4570a7e144a91ac53f19b148ce37a86f903fa0962918c6ff10ae21a44334ddb9bb636540a28d229bb704dc0998d2a9b5336a46ed812f1a8d1cbe39787f0900b21a4402485990b621623a6c74d014548be6db91911b4148b617983068fd721a43f5522b8e020c1a6d8cdb10dea2baa913c5fb0bfe10dc334522590a61e248c74db1a3da36c491291912302489c6d052299c6e107c7205227a3021c0437a86f905620c1c7058231236609546f58d6504ba387a912cdb10df20bf46db4db1a3da48946d88231055a36ca6d8c6910d4a1a8438186f51b6230ec5b4820d19ee171431182b71a19489617986a50dea47b49128c3b16d21bdc38086f50df20c1c0c081db056a276a912c6f70dea1a4435286990e021be4183823b0dca06140c08d0d017e076c15189db05762da2911c97705762c0a910c25d047237aa90fc6f70df200b40178d651afe02fc0d08182a43b1bd490dc42d0cd148666da862f1b7544868908d24a42f1bd433452158c3e17fa909c00300cd484621680a6a41f10e42ab520d817e45e2905cdc9036606d46da91911b39482637b86f51c4a310c711520783d6177c115520590a61e22901cd9d1afa34d4900c12b022947fe3bc91fd90a61cd28fdc62f1c1d47e609781cea3ef1bdc37a841f0846383c6218e0ca3eb014c05191c302351eb643987ac9cab17542ef8e54a3e70ac45ec51f18dee1bd462183d31ad20fc472651ef830e05ba8f6c6f517c947ae70785df1c9147a6431873ea21b1a3437f910d1095479e72691cf1cd54796022808aa3c7218c3c851cf886a473a8f0c047011d46fe01f808aa3331be46074787884e4662395c41f08463922393c7cb01461cac3a7471d8f0e1e3438e87270e621f248df51df8e92028a390c0a30e8a1d2438e87210e621f148dfd1bf00cd477605183610e92476e42987c4a3b31e3440787c8a3af015402b8e0ca3ab0c441b051998dee1bd48cc51d38622127c1b251cf8dee473a8e8c02304b1473e25a855aa39b310c72951cb80c6000408a51c9884e029a8e3d1c3014547068e080a2a38b214c3ac51c38eb2214c3a451c18e96450c08a51bf800a0d828dec07300ea36d28ddc1a3230d1e960298299025a0af408a87a5237321843ab51b780c6462e051918b0e611da641c8768a33b46743c351b5837604528d9c19f234946c6017813f00c546be4308786a35b218c3b251ab90c21f028d4c0a70822469e0e780a323161dd28d2c6f90dee06028d1c0bd023d46863ad88390f15467e08a80630eae467643087308ea31ddc4318750a3371be437a8254a3330fc41e951978e4e1e32417c869105d465605981cea3271e3405187270e99464637c86f72319463e0f58222a31b03140c2518b90c21d128c4c1870312062c6c68d79230f010c04551858dee1bd4210841d2307395c6218e64a3031be417e48458ce61cb63968844a2f71c14351869122f545fe21e8404a2fb086c61d517b869612128bcc6f90dee06128bbc6bd068a14d424246e78d7a138c37341ff83fe0804356517589f21b9a8b9c6b909f2186c371472f8e5e217a8b5c1cb0ad106560b481948ad71bfc2b5916b10cd45c60fd8028a2df03cc35c8281054545b63f5916b90d2204a89cc6bd08b2139429b80f5090d1e7637f91390f3945a635e828101f60a8a8b3c6d109da459638b91638d721b9a427c84f0d1945863b787ed90b61fb23afc72f0ebd457e3f4880390e6200a8aec1df0b09456e28991598d1a201c42d884ea2af1fa43fac8730fe9455642d879c8b4f008c01285a6a2a71b3426681130949454635086932229453e29a864f06a210128a6c64d0a560f0c202514b90b2216c40a51498d76170c388848483f307e40fb82e2a28f0b8c622c1f704a512c625a84b1019d12fe18e84be988710bc18e83d698771afc1504c39987230ec303860d188930ee6278609188530e661e8c3b0c1630e2375c7150dd50b8e37c82e2a28b1f1c8a1c8390eb5450614082a0a27f0294014513d8d6616ec89dc6ff103a44e642d886a83f707e40fd86aca26f10c41eb51358da21552899c439014d44c638b86ea8dd31b3c374512f82a6078a896c14d225702f408351298a62103a893c4ff0dd5449635c86eaa2471bd437c8c12897f10bc1e744bb897e1a7425d51219a7e14346a5511f86ee12ea88cc317223144762ba911b8856155a88cc3eb222f109c1e74217843e085c01451158a721c4a889c6f1075a4446288910f8dfe200c886c87310c9442e0fe8250a213215c40dc8691035441e13091058dfe1e5c423886ca2071bc41d68514a203112c05350ff819a05fa87ed0fd18d2131c64c50fd8996134462d50fb88ba117c01450f989f6258287bc1fd045d43d6378853f08ae144236ec6b10db9) (ReplayFast.packedGroup 6 0x3452285c0510dee1bd494041d5a5a201cc0df826b00a2028c3a288610eea142c0b482d5059a075471c92db233d075602880a30e8a21843ba86f50dee310c969805101461d1443087e10e92214c3e286f70dea07542ee85d90626345622284430a7e0f641af830907a90c4e34886990dda1c0437a8655221a1ac435a8d0d22ea32120eac05101461d1443087750e92214c3e286ed06260d8c68d853f03aa0bfc68a5253837e01cc16986f50dee310c92980a901624a9c94980b100ba029c21386f50dee310c72685d3046e39b2949c6a10d321be49645281a4ba0d8c184853f25020f52929d18504d24a4a607c8e124a6303c934c0af015202c4934919fa5a20bfc6ec4c0f97e2461403981bf093a494c720826b00a2028c3a288610fc21a6437a86f711c2310c35086030e0a1c0437c92d125ae4b646078c130caa467c600ce3505fe37442c08c00a33f177c8cf8e0b05fe371a96cc073037e09ac02880a30e8a21843ba850b02d20b5416692dd0e8a21843ba92d925a738d496982ff0ac6374296ece0b05fe371c96dc143039d4b663a488530f8a1bb437c85df06260bf468d52d18dee1bd496852d78df24b5617e8e38a5a738d417f81d51ba1494e5f886990dea1bdc4708c430d42180c24e81bf00e61be41699253181e304c32a8c16a4a7494c05480b1254d494e70e8269230a0144051874b10721ed492952d1884e4ac695883d6a54b48cc17e8e1e893b466c24e4e41a302390224ec49d2302387a24ecbf1254a1274919928f0a160b46919918500e606fc028924301461d2c41c87b505a20bde919924305ed0b46919918500e606fc028924301461d2442987c51c66346437682d105920c4c967c5d3046e38c2952c0a90162466c952449d97e21bd437c92bf04aa1272966c02d01094b2e2ef84a0893b2fc48c28073037e0bcc930805101461d2442987c50d321bd437b88e118861a84301850b0dda1be49478d191c0e177c60782d105920c4e028925d06c60c4c24e52bf8dea1be412a8e32a4a70ab417d48e18a1a1be48cd9253256a389437c82d311c2029a929cbf10a1a39948cd8e2504d6494c8c281bf00e6014435086990dea1be421492bf014602bc6ea82ff1c6e0b4c60992c5182e1954964cc0f258f08dc2fc52bf97e214348cd8e250df24ad43a588390f6a4afa962ce650d421a6437c860323d6303a929c50d1cb202c45f88e65230a06fc03980511be6389413580a30e9620e43da9252a587017405352c19cb21c1438086f90b0230046ea52538df2494c95a4df380a21bd437c923304b2383c0fb826f1be54afe732925384d606fc92952b7855a383a5f8cbf1255f10cc90b4bf1a43a1bd45f88668a3ab104c02891d4a4bb01441b04bf197e23984735925d24eb460471e525d97e210dc7298311082602c403980510dea06f46ff8e2f04d2028c3a488530f8a0d84909c5cd0cc937fe02886f50df248cc12c8e1903ee09b492e8dfe97e31bd43348bf10a1a10cc95b4bf1a43a1bd495c92af04d24afc28681bf24ea01cc02892971cb202ec058841701461d143a3886110c61cc43b2879102da3964058921317e20922957c50d037e01cc37b86f525764abc219802107ad4afe37a921b00b649d49578269255a1bd433480730a1a396405881bf00a2105c051874910a61f143a388630f221d943a288610e62016c21b8e49242609245f8816d016a003c000835f00ca4ace24781270241484e028921297e3061c382870317e2022c048804708092fc638287030df2102c6b5807f17e14abe28681bf00e64aec95992af24114aee72c8417255549d693a86f925754ac601080a6a4eb1bd495c92750a1a4ada93ac50d0dee1bd437c82d32562007c01080a504b249d295dd2bb257b0bf471e52bb8dea1be416982551c5d4ae62198668a56f1be495ac2fd1c6d4ac637a86f905a64ac412a928ea5671be437a8259004e1bdc21983d6a5630b4c0b59211255f10842868073255a4aae02886f50df2389472c923301624aaa956c433014d4aae12c8e0f03ee09b46f9cdf324bb028c018925ca55339f424f8daea5171a8c34c835b09821bdc9454d759aea1e1c73552a79af21e1c73852699c7a38e46b2850d24d14a967178d631c5614343c38e24a547495471b52a185a605ca923c76510c6491a94fc6f70df24a761698bfa8e9f1d3c051529b85a64a6637a86f924e14a5e6d5850d1b494a566d7841f1b494a36921928ca5270144051874b10721ed417b51838dee1bd48c152918dee1bd471a8e3d1886143471b528fa4121434717528d9c3e09ac720528b9b3a38bc944c49f19254a1e37b86f917f60b4c6ce8e2f093e1522942cdc9031235f2941c12b00c94a061ec8440a4ff04ac08b527d80a204bc08b4c018ac6300224ec49d221949ee028802b00cd49e66d892191b8149de31783b6a48709a4921527587ae3892939d1fd0fc949c63178c128e430bbc886466d8dea19b2315c26905a6003c008817307620932250c0510e41126605d850d0c5605cc2a482d109421264886526f98863982936c49f23e91cae3958e5708363992935c745014549a63c38e36a4cf0144035526583d6464a931cc431c694986930826f04e2382a930ce1d04da39028e6d1cd1cc1497e051925d8e8a21843988066a4b7127492cc4972219495e37b8e250a1a33128c9d1930449)) (q (ReplayFast.packedGroup 6 0xf360f88313242e390421186f703aa155c2ae855b091e01cc02885d9079a143c2ef87e31c1609ac17f80a30366371a287c0510626075437b855b091e155c2ae81f106b6485c72085d9079a108c34c86a10c0601cc1b191990f8205ac0b4886101461dd428747e386b61bdc37a86f923d6177c1eb8e07004e09621e6c42306b61bdc37a87450e92218442987e10f8a11041af836307b20c241e691ea8bb307c418992171c82108c37b81d50aae15742ad848f00e60144188835f0f821f1443088530eea1f843a48441075a448c0b581690146143e13792dc86271be40f881d5086a0c4c17e8e3486271be40f881d508564b540f881d508621be495a831303e2075421c8e4125321f8a189c1d5086207c437c92b5082201cc0f881d5087239043f1826b00a205ac051874910a61f143a288610fc20b3416a86f70a1e0c448ea835f0bb2177424785550aba0c4c22247e383e21be495281f103aa10e47208431086a104403980510d421a6430187e31aba466c70f8e0705fe09bc949920b0e4d35768f591988fc707c40ea84391c820294039805102d605a48cd8e1f1c0e0bfc1378dc9028646a239fc02d06220f7404187410e7e214c43187c50fc649320f8c1d50dee1bd437c81f1015e02a4058926505a6357473192c323e249ec88e8dd51ba2371c8e792171b2a3794955c2b30c5e2dfa93dce630a7a1bd437c8e591a2e384c159921716fe18bc7384e63885610d47264d5d83aa07c405780a90162357493282d300c21bdc37a835b1cc6155c96192690f0e0f4c6ec83f50ae60e82731c1d50862398a6aec6f71ade44746ae526986b61bdc35086990dea1be490b8603181e44746ea8de51b8e18bc6004c0f9cb239c43178c0ea4cb1bdc8ff911d233637228ffd19b1c55398e0f880b103aa10ac9578e5923364a6c7154c0f86b61a8434c86f50df2303c7094e5d87a6113473841f183aa07c421887578dee1bd495841f1a4d206f40ea80510dee07c4208855b0aae123c2ae8e6323fe39248e784a91b4a397405d8137022e1d5c430877524ca19b473284191cb244740eb8dd4a4cb369413492531c1d47fe0ea81f11cc61bdc20885570aba156c0de8061083e104c90b872b17e239c48e784a923cf1d5c88e88611bca36a43ba81d69cc71bdc20885570aba06f4028841b082a396488e85711baa39740a2806b23fe075a0f8d26904d206f40ea807300a21bdc051874910a61d640f88e63253639248e784351b4a156c05d848f0952045c09b8e5c9cc707c4934826900e606f402880a30e92214c3ac81d50496485c5f8c6f70496156c24780511cae2fc425480bb022e04dc73b4d17a3ce369a5f8ce57239e36ba390c1bd00e62fc2125c4350872395a0f8d26904d249ec94d81f100e606f402880a30e92214c3e2874510c21cc40f9925d0ba608dc73141f380a2001403341f1a4f60d6c934826900e606f402880a30e8e218c3c8876503e2383c8f5926483e3194c34c835b0d42180c1698269037a01cc37686f50df2143c317824d181a092c00681eb03e607c42ee816d1a2e1c8293dc1d50dea4b5c934826900e606f402880a30e92214c3e2874710c61e443b2874510c21f8439881d50dee18ac955924d06be0f641ee848f24f6156c21c808f1af14b5e73292d3887219a2955c0510dee4aac957c42b087239c2926c0510dee0d7c9268440a4d306f40ea80730dee1bd437c926908620f5c01392af04b21bdc37a84310aae0f4c1d59209082a113471552af8dee10c437a83d7004e1be412c86f708621bd41eb83090756014490492cf0f8a214c3a480a3255e490a934c1d51bbe49a4395927580be4a9a934d27504e206f40ea807300a21bdc051874910a61f143ac9269246638949648e23239e10d46ce855b0176123c2548117026e38b2964c31125924b3e02886f725554b26919842b1c564b3c8ea5269a4ea07548cd9268a57b014437b8e0d239e10d46cd855b0176123c2548117026e3852955c55b091e0d7a953c435014d35d60288d74a4d309c403981bd00a2028c3a488530f8a1bdc7128e072526388c8e7843524d23672949c0510dee0c442ef836523aa123c71592818856156a93ac1d51bbe4afa934c55b01760acc24791f48f971d2442987890e8a21843988e3324663874179926100a21bd437c87cb03ce492c12c8223024e007c01182b3023e36ba929c2b30f1945d690e92aa9bbf10e490b4bf18176127615991f483ab2fc40ea849d1bbe236c93a4d758bbe464a46dcd7500e606f416988da9aeb02a40588d7491b71bd437b8c431cfa394c211826b00a2028c3a288610e621d2442987c50f12236c3a588390f6a0bda46dce7d04d6394c21180510d421a6437c8e190c0607ac2ef822b11b60d841b182b3000a123c6d58065024e048a6efc1d511c3466c717449d97e2075473e8e61093a02bc6ef82ff1c7a466c4704d1b9c3239f435086990dea1be47298c0f8c0630062ef8c0c893b075473086f9257a2fc40ea8e7d093a48cc470d29b1c5d12765f881d51cfa107c03981bd00a209c4051874710c61e4470c919b1c5e18bc16981eb049907565f888e1093a303c929926917e2461403981bf093a238460792531c8209ac02880a30e92214c3e2874510c21f8437c92d103aa4b5496886f50dee310c38287010df2304c6008d1580a21bdc37a850b0caa) (q (ReplayFast.packedGroup 6 0x1bdc20885570dea1cac8cf8e4c86bb1bdc20885570dea0d6c2118e5d0e550c4e37b86f50626461473e8423083e49bc8ba43138822485a0e8c1bd026e01cc028831306ba485c93080a30e92214c3e287590fc6143c95e8313026e0d740de807300a2485c93080a30e92214c3e287590fc6143c3a288610eea1cc437b85570aba156c247853d00c21c8468b911d0ae207448e78d951b52075a0e8cdd11c9e05140e8924b030e062c6f891e51ad11f8e37b855b091e01443f18bf086bb075437b86a10d3210ac21a8439255e398c6ff8e128627075437b83131202029a189c13703aa1bdc37c831324c20d74926842917eb2fec16991fe86bb06f4039805101461d2c41c880d03aa1bdc350869906b6180c1ae8e191c2638742a48cc50922174c70a83971c350d760ea86f71b8e06f403980510146075437b86f9253a1f2a189c1bd026e01cc0288433085a10dc72c8e131c9a0c4413680a30e92214c3e2836103e71bd4909413786ba07cc705831303aa01cc02886f717ea156c90b848f24c2390409b8e478dee1a8434c835b1bfd2fd60ea8073086a10e42188e351c8238dc2ef831123aa35d43e188e190c61f3a0f9c1f306bb104420a84190826485c8c141f386260d7490b926103e618ae02f80a683e71bdc2ad848f242e01cc0de805101461d2442987c50c561d1c43187cf0e8a21843f087310aae157437a8e5708820f640f983d31c9107ce0ea807303e649dc8cd8e228c5701443f1435d837a0c4c0ea807300a210d421c843124c2028c3a388630f9e0d747068e0f1c3a0c4473b435d80e606f402880a30e8e218c3e7874510c21cc434c84390d4210d43018431014a07543158e4906ba07cc1d9462b80e606f402880a30e92214c3e2874710c61d943a288610e62075437b86f90c560b4c0b98bf5016a003c00080bb0bbe0d7c03292b31b5d18ae03981bd00a2028c96587ca8627075403980510dee1bd4189862b1c8e238471e8e35037e310c71b921724c2390405187450e8e218443187310f9e07cc6ba4e478dee1bd420b841323992386315831303aa485c930917500e606f402888e10145390e156822a91c31d1c43187650e8a218439881bd03aa01cc028926911c237ce16981730002019a470c6f50dee310c3a58839101a1d1c43187cf037a075403987cb11c215142af8e431be60ecc21f8ccc9c87482471683b306f20f6c7104d7b80a2028c3a288610e62019c00191928c570c4c0ea86f70dea18ac71a8c43086e38dc720919b24aa387a6bad2771ae918ae208831303aa01cc02881bd1af649840518e43249905c63a388630f221d940de807323061f2c31581709c871bd437b81d524d205c4664836f1c8505c63a388630f9e1d940de841103aa01cc8c187cb07660b4c1ec83db07ba05c47238d79030e0236023808ca4d31d14430873103e549360ea91758dee1a8434c86f51cae180c6648e43998a19546664d7b837a104403986f50df210cc21b8e491c1a09b4051874710c61d943c887cf06ba0ecc31582551c450d761ec83db07ba390c8f08d688627075437b86a10d320d6c18992170c060d747058dc71c810d76189921724c2105403980510dee1bd40de80a30e92214c3e287e325621d2442987c50e8e218c3e7869906b61a84301841503aa01cc1ae925d1af647ac2ef8e77a4ee47c26bdc74910a61f1420a81d50d320d6c350860306ba49743a388630f9e01cc73e8e651c3a12441d985d71cee0f6c73f83911c8d0d7637b835d19891f8e1ad835f06c60c2418887e323d63992189c35b03aa1bdc3508699062638f470581bf1af639046ffc6031b8f177c6624d7b882a01cc02886f5086638dc6bd921323a935ee3e288530e92028c1338d75a336387a189c41506b610f40398051037a45d4930843b01461d143a3874910c2218c42987310eca1f146e3848f1aea0c4c9058127029a0194002802f24ba36342ef8d7a862702940ea83129aeb01cc0de805101461d2c41c880d03aa1bd437c9287255237fc12c849f03ca35d46cd4dc78e92214c3e2874710c61d943a288610fc21cc40de841503aa01cc02886f70dea0d7c1b18309000a003c1ea806502e605bc1ec812705a6061c22087cb0aba072c2ef81e31b8d482e0528122a2eb06f420a807300a245d4051826904da47c68cd8e06a2eb10cc20a86f50e8e1d2443188530eca1f140f8921324b90f360528313824a06f403986f50df2008c05a80bd04b205cc0b782d3250907c60de81d500e6003c188817305a645d20eac1d503e20c4c05780b123024662189c3cd06264b0a71dc0bb24f90f368c091f10ca60f340f886f70dea38d471d8c43245147c618981f1242e39028c5c4e7097938ee930918a826f38d48e784a91b4238ec05d81bb026e46a605191c3022d462e1e681d50dee0c4c2ad81f100e6014471a91cf0952368471d81bb026e462a8ccc6f72331467e22683d2a33338e488e8dca9abb1be40d982fd1b9517662738584879b0c4c961831303e207540398051242e390421183cd0bb2143c3e288530e92028c0d98d5d224637548cf8dcaa2471bdc88e82ff1c7135760f88313242e39042118073079a176402881d50a1e1f144298749014605ac0d983ab24d24992287c42306b61bdc2ad848f00a2143c18483110fc647ac1b147e38dee1bd41eb45d9a3024982287c423259d) (ReplayFast.packedGroup 6 0x10e43ab84110dee1bd437c8499030a008c12c8bf104d234661368e0697e348745258726893301ac21c87570822487452586f51b6609b424c41f3a43a292c03586f70df207cc6db8185003a029c035922f1b6e1bdc37c8185017e35fc095921f1b6201442088433087210dc71b8e3d17e238d2661c18517f3007405341f38dea487452581f30cd1292e03580af015202c46ec8d6f236636f20f9c06b08721d5c21b8433082207cc1348075243a014437b86f901461d143a4886110a61cc43ac8bf5149636f43959191030a369c05a80bf093e49fc6c24bf580d6014437b86f91b7246440c28da3017e36040179282949701ac02886f70df21c9c6dd8e61232206146d280b5017e127c93f8d82859346440c28da5016a0acc93641f3a43a292c0f992331c560b24961806b1b6a46446ce86f70df2061405f8d7d025600bc6d88051086610e421b87cf1c5e23fc5f8c3b100cb127c032835f0fc746ac39847c180d61bdc37a86f91b6e1f0470f41f3a42e292c0358433087210dc3f188ff0f9e1d5c13681f2949702c48ff41f380ee1044035805101461d2442987c50e4e36f439581f32322474c6d348ff80d61bdc37a86f91b721f0471147e380d61bdc37a86f91b661f0470347cf80d61bdc37a86f91b7638943e0d1d103091d5e0e081c51b5646446df47278dea126690981d580a201dc39391d480d746043e781d500d602c43ab87c10dee1a8434c86f511fe017496887e31c82029c71b8429093218bc11b8e3f0bf2174c66148ff8f9e075403580a901621d5c3e086f70dea1f8c6b28e410f0e38dc31788ff11b6260621480a691b7382c72086f70d421a6437a86031c6a177c66147e383aa4a7c3e7c1d500d602c43ab87c1015e1a8434c92bf24ca1f3c02e92331c5e4b4405384290a1e08dc71885f90ba6495a3e7d1f10eae4afc0ea87cf1c8e18ac8ba47cf83aa01ac05887570f821a8434c84290c0649342ef87cb8dee33123e0c6f70df22fd471c4757a43a01ac05880af03aa1a4437b86a50d321c0437c8e391bb247fc1698757046208dc6fc82a10dca39b45878bf905320aec36d8d851302056473347579c721bdc37c8e13055a2dda39fd1fb1c3904de16982b316ed01ae09b805d00d61cd620880a68593104420a84190826460c33687571c9101ae03582c9037a357417f912303e10b2637c82fd059201ac09b923300ba0754053850f86ba4a7c24cce39085238d2168c2d11ce210a472b435d9c5610a471142d1885a10dc72642c98df20bf403581372466075403980510592485c94680a30e8e218c3e78735093201cc028813724660b2490b928d05a10b260358137246601cc028835d0e564a3405182c91c7210ac71e42c98e8e218c3e7806b0e5604dc91981d500e6143c164842b08624abc0b88e588e5710e42168e6a86bb01ac09b923303aa01cc028872b251a028c3a388630f9e0d7439ace1f1c72390496881711c6d1cae37b86f9085a38e494e8e2a8953156c8c5855689331d2442987c50e8e218c3e78765026e48cc0ea807300a21bdc164855b091e1d5c1af84a9001e4a82164c1d500e639f471788db02e23982035c06b258604da035c6f905fa01aa0b8c31124ed059e37b86f917f501ae0b3806b037a07c421a8e3480d7059c09b923300d6075437b86f502e2387c71a8e4118864a8a0b8c137246601ac946807300a2028c3a58839101a1d1c431876502ce075437b86f902e20b2494e84979c5e10d471142c9a466017403986f70dda1bd437c854917f633242a2848f05a60b242ae85630abe482468c84991b9238b46ce81550242078c05a91ee82cf01ac09b923303aa01cc02886f70dea1be424b81bd1aba07c470f8e41086238dc188862f1aea2fdc3e8816710a61cfc52587351aca068c8d88d7e892f04dc919806b251a075403980510146125c3a388630f9e1cac71e8e41086238dc1888d748e5704dc919806b251a01cc02880a30e8e218c3b2874510c21cc424b81d51be6143e9198e2f086212a63a488530f8a48cc3e592c91c49125e035813700e60d7472084a10ba608dc71f435d80e60144168c0a303aa1bdc37c929d0e9620e4406813703aa152424b82d080d704dc91981d50dee1be421c843703e201ac71a929d1c4507c60de81bf1c7901ae21c8137246601cc02881f101460d74039805103e2028c21986f500d609a471b86650622075403980510b9a47543e087c310c2218c39887650f9e019c1db8001048e05ca035c137246601cc02881f1014610cc21e86f51c3e4aec332923300a217348ea87c110c21cc40358067028604d40a4813f005600b401984a91b3a38b46be8d631c42068c240912c83e310cc37a921303e112a66e582691b910d7671e82691c5d07c63a488530f8a1d1c431876523aa49740f88e36826f1be417e813683a3099c8c7413783aa1bdc37a81d1026e104490b92290952498a09bc13703a238e40ea807300a21bdc1ae8e3d233210ac0d992170ab64984254848f014638d43a491cf10a636843ac8e3a86bb07440ea81bf06ba485c254862b1c6912a67208e471c150d7609b81d11c72382c0398051084e10a42168e371c6a4984189ce410622177c8ee41d1826e075437b86f5037a074420883130ab6155c90b855d06ba143c62191cf09524a5439591f705662f02395c0610dee39c48f38bf08a1f)))) (q (q (ReplayFast.packedGroup 6 0x2d405c8d8d029e047a287c62d06b610a42878e371cc20b4c960450f8e021c142c0850f1c7a4a6c73e450f8dee1bd4286850f253e372c72085630c5e32ea316c62d1c6e0b4c962462d8c5a38f473e82d30c5e346a316c50d253e236c3178e408933019437b86a10d321bd437c8d331a6e34fc6a982d30c5e2fdc89091cf0c06300469e43cd80b6029c03286a10d321bd421b83cd093234921e6c437087248ac163805b05a2019434886a50df218b41e68e3d1c32352c1698153023e0ab405a80bd12ce1dac6c482a301ae2bca316d1d71c6e383c31692b7244a1eca316d2b7249d0f3621b843924560b1c35086990dea1a8c316872709720e741e6472782a6048e02d81228ddb143494f462d8a1a019437b86f9253a34da285ce590166375224ece390166372a1aec0651a5602cc6a142c79b6a1274163835d092f016c053435d80ca34d47198e071c3e1bdc350869906ba14f48e7911d092e180c71582f7047a38c4156866f17b50d760328d3502a638bc1ae836d24150d7635086991c46180c17b9256858f12746da805b237a029c6e48e251c66107c703805505a21a8434c82c7014602cc715835d085610a417b8e2f0c06495a163ce33083e381c02a874910a61f14163849706220bdc1b042c78e9620e4406874710c61d9420f8e1f0a1a0b1c2a4449d80b6029c0328d350d421a6437a8437093308f41e6c5ff0cc90b46168826904ce382a168cd191c3d0b3e9138664858f123c1e641f390721d52032d18100c904ae02891b6810f127c5da406b893236ba032c06b1b62014437b86f50df201940438db7245e39040c2921f004a02fc6bf812b03e601d4135862f1c6e0f5c20884270862292c71e81c3236d07ce3e08087810e4b0c043806b0dee1bd437c82cf03e6310c1eb8db9004a06120f9c065010e0b1c0f942cf80ca021c16386990d420d6c301806b1b8236cc2ef891b014d0b1e37b86f91985021e0358db10dee1bd404382c724660b3c168835d0c5e18b472484291cb10b3e052806524660b3c37b86f9030a008c11786a10d320d6c96342cf80d636c46de8dc125a24862163c06b010e12743ab80651b621bdc37a86f924c20b3c168850b2322061401180b5017e09641ae862f058e18b662192d11c990b1e1638a4b08523922285cdbd085236e224ec06b1b621bdc37a86f908564abc2188dbd1cb20614317802304b238aa167c69900ca1a841ad8603010e01ac35182cf25a239c46de8e131cd6177c8c88da70982127c65542cf80d61d5c03292611b621bdc37a86f903e646440c28023016a02fc12c82c7015e02a4164849d0c5e37548d98d6a85931a64350835b0c060bdc16741f380d636c46e0919b2431021e05280650dee1a8434c86f50df2021c28582c903e60614011822f0c5a310c963462d887a0dbc21d42c980d6021c285875700ca4984164450b814a01ac6d8824b254e10c447f862f1c910b26058841100a21bdc37a86f903e646440c28023016a02fc12c82c70756310c9048e0d1b46360403a82b302564702163c41100d636c402882c700ea028c3a488530eb2142c3178e0f1b4a0b246c1450b80a236bc6c682c91c390b1e208805100c21f3c7038d9d00ee0acc05191c3240507ce0358db10dee1bd437c8db91b82310c12a9218810f1a6403282c7010e029437b86f9030a008c350835b258e08ba043c6f90dea1bdc0c2802304b202fc05a919100d636c4043843103e607046d78da5093318bc6ce41f3a48602c4208806b1b6201440f982f700ea028c3a488530eb21cfc02885df1b5e3634164c2b3240107ce1ad86990d42180c058841103aa383c1648da4810f464434c835b0d42180c37c86f50dee06140118259248602d401291a5030e02c421e841100d636c4028875708760f541ec849903e64a2c03a80a30e8a218439e87e1088611042b18167048a021c3e58655093b37948d98d7889330d6c34c86a10c0639f470c8dab0bbe0b220f9d243016201ac6d8805103e60bdc03a80a30e8a1d2443088530fc21f142208d150a7e36bc24e8e1c85ef38cc2ef8e0683e70d6c34c86a10c06490c0588051059e01d40f942cf9c0e3674164c2b317bd0b1e058841100d636c402886ed1a26370413882c9246646f46da92190c5a10c43ab8dbf01461d143a4874b10c2214c41c87e10f8a1ed44068d1505ee152416382cf24b50b260358dc106b636c437b86a10d32180c6d985df233648642188cc500d637046d985df06b61a64350860304e202c421e841100a21d5c21d8dbf123a07ce05187450e92218442987e10f8a142a032c06b0dee1be490e8a4b03e636dc0c2801d014e01ac9178db70dee1be40c280bf1afe04ac90f8051082210cc21c84371c6e38f471a831100c907ce37a866903e6487403586f70d321a8c21c84370e4e0b246de872b232212646d3472780d610e43ab843708224874525805111fe01d413480a30e8a21843988bf4859301ac21c8437086607cc37b86990d460b246dd8e612322369424cc4c125110b26164923300d610e43ab8411014a487452580510dee1be424c9191030a008c05a80bf045e17348ea81d50f8e09a441c8e2f1b3a35f43ad849f24fd1266164923300d610e43ab8411243a292c6da82690e4d0b2603584390eae10cc208921d14961bdc37c84991c1e1f3c6dd8e6104da01d4164449980d6) (ReplayFast.packedGroup 6 0x46d20c4c1b303111c8637892368e031b3c8b946e78da21b9a375c6b90dd51ba635c86e88ddb1ae489845c58d761712152c6bf0549190e37a8642845f017411742e18df20b82371c6b90dc5121e35e84868a3f1bdc28f46478dea191a290c6f70a41148e37b85228a3b1bdc28e411f80b6047a092c05b0249048602d81208b871aec2e145cb8d76172a2e3c6bb0b8d172635d85c8891b1af424644898d7a1222242c6bd0909122e35e848a8c8b1bd432246498dea1922320c6f50c810a8e35f82a2854f1afc15346e58d721b9216fc6f905bd149637b85248d470eac01546918d7e4502336c05d21ed18b60328d528a9f01946a3450f80ca350a285c0651a7d12a60328d3c893b0194699449980ca348a1e6c0651a490ec60328d4c875f193c38940639bb6018a1c4c05b029a468a0c4c073017206240b643758b4600a217dc79f05ef211c3cb42d189da1b44371424b855a092a0b5c073037a0b4c13681eb056609343c8886302d50b3e2b981e28593017c1ba424b84da015412542a185621e32125c1bd05a6463c17d878910a61eca124c0651a460ac4699402ba30200aa09bc7b90fa901ae4308762805700ac8c8816500ca1bdc37c806b1b6208c411a8d371a4634bc09b81c1055e46940c2819d016a1e9468f413780d648cc01580651a7e34d409b862f1aa5054e0128358826f019469581b700ee48cc02e86f70df2092490e824b0b9a08bc043c023030901ae015816500ca1a4437b86a50df248ac8d991a5030a0674011923b05a201ac9178d371c1635946bf8e1f047248841518deb05620bda035c6910e0246440b28db123661bdc37c8185004648ec34c91a5033a0e2411e86e50d4208e438185c500d61a9415180b5003a029c16792270542054c1c18447059204dc04382451c0a363417bc29914dd054e38287030816054a150c06b054236946c1812d05ed054e04381528713019438286f70e0634cc69f8d231a3e34d4159862f03b604b46a9896f243a0eb4205896885930b2471142f7838204549288758859f1bd416742a180a601546cd402b854200ac03282351a490a86150802b00ca08d469b42a180560a8417b823505a6019437a86f91a7e49c46a942a18056019415082351a7d0a86015922b05ee08d4150435d804e0d62150c2d306ba1a9434882310542019469786f70df24b0c8dd84391a3e448414c8b0e86bb019490e8d430e0a1bdc38186f91a3a102c1ee8bed224210e496142f7805648cc03282351a690b1e1b884bc8497019469a835d1a8634f4134841300ae0c448ee4249886e19b20f8c0551c85028e3a580a282d71ec492741539ce235e473f83dd1871053e2808584826f1bdc37a86f916fe2ddc1d68b70810f021c8f6865517d1021e37b86f517722f641d68b8c80f710ac053402ba3361a8434c86f50df200ac03d9279037a06ec0f88e371c16387c7208da1239e18bc3018e3511b6177c0b58c0c80f701ec6db8ddf0ead01ee6ef81f080570b448de814f010e49e409b8153005638dc7058e411b4218bc15880bb03d601540328d3706b61bdc37a8bbb252210d42ad848f02361d6c41c878b045617541c48e3e80571be4169802b1c1e36941598b8480570b441ad802b00d70ab424c402b85a61bdc37a86f9117a2ddc5bf83af0a1a01ac31783b10176387473e824b03d6156c247872102361d6c3ac883910a61c8c3c98767002609240b6802b00f6061c0458d7882a704dc0438699029e1a8437a860302a638dc7058e351c8236842ef862f23e5054e34c80870d42180c09b9279029e1be416981531c1e369473291eb05662df20a9c137010e49e40a7815305ee10ac16342f78dee1a6435184a8858f0b4c16386f70df20f3417b8b76879b1a643508603079a12661578d9a879b1bd437c82b31b4636bc0358c0085ef1a6435086030e0a1c0c37a86f916fe2df431783ad1c3a395c5b885d7080a0e5473f42c780ca1bd437c8d331a464aac6a94137810e49e40a78e1f1c0e3674159813706b60b1c0328d3500b24a9a163c6f7251e2f0209bc6a10d32388c30182f717bd021e0a78065026e36dc6928059062636cc6c782b30d321a8c6ef8db90982021c6df4137829e0b1c09b816780be0c4a09bc6990dee1a8c6ef84c1026e059c71b8e0b1c6a38f46d0849f0a1a0ac45d341678d461a646ef84c1243a1be41698167252e0f347078e491cc20acc24f8b74879b1a8c34c84c10e0a1c0c37a86f9252e143470c8e5305662dfc5ba83ad092a2dc473a8393080904de03286f70df234cc6918d37224204da163c0651a6a387c7128e071b3a016415982c7062710dc05342c79b3a1bdc34c86a31bbe388c2608e2f093e14345d3414f879a49e40a7849682a70b4c37a86f924e21bb473e414f879a0b1c24c814f0e4e0db424c872702a6016c16886f70d421a6437c86030c5a44742a7912f030e08f408f80b5062638dc7078e65256e0b4c72a8b7c86271a6435086030dea0c4c7058e391c8238fc72a862f0cde33fa189c6f50df20b4c3b59271055a38720a7c2c7079a104416891bd0a1e473c21591d7029e38dc7078e490a163994051874910a61e2495b9206829f0f348de82c70932143c8e791d7085614f420882d1029e382c71a849d0625053e08882d3029e303c68b414f85a6475c94d841100b6379405980a30e8e218c3b2918902da)) (q (ReplayFast.packedGroup 6 0x3926021808e8a8f157c2a34e4785ba05f2721c1f704a138ee02d8e3a9aff11846bf4e418b1616e271fc72d10b938f6324864d079d1e0e3c1873a9c77017c25d4cff882a33fc1b14e39805a38de1ee80829c6b01240854e338bea08ba718c1bb017605b2717c7b90e9538b662184bf1c5719343214e2581960612711c0532351388602680289c3f108c2e983609c3b03140924119836a471c08c4e1b860e06943894e198a0a1bb2553cb1b05d62a9a70ac1e10a5e3722709c07b0b09383e3f787971c1538361578fea9c1716242da4e0788a613142394e0584761baa6ffc0f3054537e607d82a29be714bc2424df188c2147a087c0bf02f904260878017021137ae1a385c29bcb0d2c2e14ddf890a376e35385c29bb3116c8bb4dd588b612126e8c44d22b9372e38b87129b93161403d857e9b8f1d146e0c72d0ced36fe3d7874a9b7b1b448b14dbb8a52116c2434db983c21c642c24db78fd6206c2d9868708e136d622d848a9b670a041514db186a2122a6d7c34b1b5711642444da9869612326d3c21b054d369603781629b471d143d486349b4311642434d9d89e612126cdc3510b91365638c8d8f8d7e1c4a6c6c5970c81362638c81df060d361629583c30a39360e2968d7e9b03204c2b34d7f82f2147a6bec34b229135e62cd80289aeb13bc6b7c06f075135ae3f684729ad31dcc37f4d6581fe122a6b1c59b0b3200a26aec7910e8d354e22d851c9a9b1a3c3894d4b81ea121a6a3c4f30af5350e2cb85c485b31d1c13c87ad05b134fe91886dc9a7b0a0416f4d3784f20b6269ac07700ea34ba699c859106134be2c586349a571c643894d2588aa1452691c2dd05f9347e02a87c923b6465c8ef80090449347603b841f0f81346e29585229a33346c0dd8d189a37346c7d781c3207d346e0e081bd038a3eea68cc1bf037a400a68bd1e90f8534561888d1386c233fe3f180669987014c24f841d228a046a65dc59d0c81303e29981b098031544230851c8a33146487f4bf78b3a19a25fac66f0ba619725f8c2af0229160e280857d8b061c2c2be4bed81960a040be4bb983820acc08a4ba788c2149c2a5851c96fb047c09284ad02c52dde05f819d02f90216056803907c202122f8c6db0c2506060be8181019a14721bac5a506e917ae01280c101860b242f585f10d592dd61fd88fe96e30e640ae485b8366216a17dc2fb04c12c3e21a82c894971e7414e496f805a0f844b3d2492472020a47fc3050e25236e3268646917b165c2e1480f901e1de2439c0a910e300b4924486f8366018a3a1c2d3037a05b2040c743010121b68508565214521ae180871290d3041c08780c11875219e270845922ed2196185835e90c702f4092486180b6484242dc02d0316018a419c83305ad214e008836090a310e4335484f8b3a17fa425c2b10e56468411448478856156215ec2bd03a120f63ad878a90770ac4395483987c2020a41ac535090d20ce3d68746905b127c08d482b81d6084c01447238aca43920f9c1f30e4507ee0fd8220905310a4164482787fe023a15ec78b0eb60af2412c64d0e25207e89d85b8903b008c06382a3044120661a3864f22a2170a40bc2b103a2468439547b18f621a323a1c7430eb2073a407d1fd24910ff61fe808e901b04fc924480b86360c64356430386061c4a400c74b0f72159a3ffc2290ffb47641b042f5a4820bd23fdd1fd00cd1fe602a919283ab106c0ea471d80ae1c723f8c0b1088105c603b81708a9310942a4441d883a474a3f3c05f13011f8620a925c8fbf01c496647dd8d72449a033c05100cd01a602880688c6b1bbc31a46338dde18ca318c6ef0c61144637885108b6f1acc2db45b98d6616e20b6c07302d9088e02a8222810b01c4042416f80e605ba0b9c07302e50d8602b8360810301c404043b580ee0ed21afc05706bd0d9602b836486c7015c1b1422780aa089a115c0550455089602a822484530154114411b80a6046a08bc053022d04660298118822b014c08a43b380ee0eca041c07101050a7635b829c88eb1ad423a44798d6a11e223bc6b508ed11ce35a8472849b01d412643b780ee0eda16bc6f305ad145637885148a271bc428942d98de60b62238c6b508e116ee35985ba8b671acc2d945b58d6616d2168c6b905a11f6642d884e83eb216c0fa47d590b61fe23e7c85b10391d2643487488f9b21a43ec471f90a61c7a3e5c853104d1f1642987fc8f4f214c3d3475390a61d4a3e0c86124d51c6e430871a8f7f218441a47bb90c21f32394c7bb0e511e8e3dd87a28f331eec3cc47738f761dca3b0c7bb0ec11ee640c88168f6b206440547b190321fea3d7c8190fe11eae40c87de8ee320643b847a9908e20ca3d2c84710491e6e42387dc8f2f211c40f473d90e61cf23c8c87310591e363dc883c8f131ee441547838f7220023c0c7b90fcd1dfe407883a8ef7203c414476b901e1eaa178c83905e11d9641c880c8ec720e43ff475b90721ea23acc8390ef51d5e43187be8eab218c3c146ff90e21bfa3a5c86f0dfd1d2643386fe8e8f219437f474590da1bfa39fc86b0dfd1a36428868c8e7b212c34642f18f5e0bc2139c79b04e507d63bf81f48e531e040fa40138e52004a392c72500251c8e39180128e3f1c7c009471b8e36004a031c0af00a2018a17ac2d3037a09a417a41d180aa0742395c0bb00a6) (q (ReplayFast.packedGroup 6 0x42c43aec30b00660ac49628731235646bc1b080a1045100be1588135016e00bc3ae8115013e0254114919d24911d76017875d2286465c39b8229012e2032964c28105c14b1e091886302c51c76689871ca58b04d4034522183d64882601c60d0c16300a960c32d1c814afe2638453094d4af617682ef15014aee2978486a56f1b243628d06a56b050474849939396264c19689a29883382c2da858b1881210e2dd88430ce54ace2b28444a563079c1368222a55f116c28f52ab8b4200a2954c97d12ca0adc4f052a7861a0f6c1d952a583fa094a951c143015e4922950c4310a36155a94fc64d0b460f04320529d8bf21b4c092529b808e022a94cce9f026a3e62479c4c9099a133c63548e791e6239c26588e491e7134426388f2a52f029402f8059004200543128359089e0e82441c88300be016c26284d11102222c25d853d0ad948be2ef922e8ccf029433352958a7206c2949c53509154a4622a84709c5f38bc2b7528f8a3605fa040c0ab01014a3602d805f097602946dd8556a517070c24f81168c030704300418f806a063c07152898b864a1e353848aa50b017c02e86d30bfd4a0e36984c0a4ff16542e1527d83ce088a93dc05f00b61a9c34d84c083df04bc05781eea4f31aac34f84c0a4ef07ac3fc5271826606d40eb526f803a005435f86bd0215259e78e83df1d1507be0c5896683db07bc0f6873ca4db1cf442a526b8b2a1712934c6a70d3612f2930c6bf2229494e2c485b28c0309b492945fd8c021a6c2fe51b7805a46da4b3c02d12cd36c622c85351b61455e1e18640a15b0c441d94e4f8376393a80bc8a3116a08344884d138022000c689456d8ada1c5c93086270dca1b3c92d90ad0a0a221a7c9c32707453bd602d80591f25240e39891ab06bd15b6313871724c215b421e805f00b213b427c83a3064e4984261805b0dca1b04367925b1e2e3bd448190170bae04d48165017919223ac47b84530226455a481c05b00b23ae479782b112053c5e02f805b00b23c5c09a9016a4cb1b448e652618ada10f4930526388a611c2930c05f00b2189c1d35255814a017c02d855924aa155a92ec05f00b6116425e525b814a1b442ac46678c9a199a2b6c56d24af189c376525588c212f2928c1391d493e4e7928f93027a43760988e909f27016c79280591d2b3a940968e949e4b050c09f81351f252fde11591a10235240e2eb88c88adb494405284ed0ab23c9427c84c300b601648568bf71192240c47588f7233e114c0e3856c9deb017402d80591dea04d47f650ad814a017c02e85cd0cd6427e86e90ab213e174c85650dda4aa436c2ea90dca4ab175c2ef90f29e4b016c02c8397204604d479252518a0a22325fbc0a500be017436785ff17ee1802927c015003e193c110524d8a5a05e40d5456d8ada48e691c9152a4170acc83248ab9156482a8abc4a522ae11c2921c05b00b2490c75a81311da9490e0a181351f99490602f805d247716542ff52398fea204291bc4530eaa455c8a9475581b6381a108c1e70f861f243aa91970ef6084411382b70c2118fe31e863f0bf10a8609a82a08e3b1c7411252338a5a06c2918c1e7245f09bc112522b88821fee3fd87e4a453198c2ce85f8a34f06dc8d352278116445404752258a1a05ca0a6c14d02414886133822aa43f012c1ac8481074d487629583bb180148661ab80490b91484e273857b1c764402318c7450f5218c2905c87510fe037c43c48ab9156223c06d88929157036406b88aaa41324f403f892ca40f25d43048972a2b71bc413d816922b5066e03f82ef0335480e37c8712a4031b0c36e4829874a20a41d451ff89f245da8fdc58b0b6547de2998580a3e71a1c23785b8a3bb0bbc8ee51f18e2247be0d691ed9c9206aa8f5c3c3081946a62ca91a8a3cf1eac41051dd80fe47663a2879b07d1475e3858709077a102a8e9c6550b1a18c28e8c33d069e00a20cdc19b22c211da0a9c01702a5210e3e78842a39f1b3c8e6c7170dc9471e38b84fd22c5470e3a491bd8d0611ca843c2af210d46d629f919ea36707841834ff1a00e0ab47f851b181b242828d4c6170b854696365858d2219402e0d288fe9ebf03442394f59a0163d7c1ed8f58a0170f741ef900aa137099c3e05003a0060ac484d51a38e2e0c1a8cfc1131fa2050c75c519b887e20028ccc7172315464e7178568a31f36fc703518b8c4e1b926dec4ed1b79462627f9162a30b13a46de5183889a16128c0c32d0b651a3634691758f5e11c28b9c7af0d1945461d690f4a28b13ec243514180de187c2778371074944c6379874aa25f01bc0b0512d8f2e1e7a893c0d1035d448e29784df1b4144862c585b4a23b0eb428850f789a6439622a8472a1473e4479a818b1f25428622984c908e540fe366811309920364252915708e53eee3d187f29cff14f42894e7d8e8a1cb43384e77908a1d1273ac7450f2e16ca738c7a90c65345620d8d149abb357431948338de60b9c4194e6d8e16399a735c1e11b491dae3b587389ccf0e241834e6588c2148a3efc02d249248e43ef472f8e5e11ca6b5cd6b0e7d398e6df84709cc31ac436e88571cbb206c3a486810b69396636884f122c920ce12288328407080c10286ac9caf201440985689cab15cc2ac4e53883e0c442ef83649c9f02ec7114df18a5637c2726c26d038a477a07bc0f7054d) (ReplayFast.packedGroup 6 0x684245425384a60b8a9f4c2bb12e54f9e88486dca7cb130c69fc6b11a7d4f8e39f93d5a2aa1f3c14e93d50b714f8615b8a16a7bf0adc9eec2bb12594f6e15b8b94a7b3166c10a85c4a7af1b4c35653d5864e034424553d38a52116c026804909154f4635b8c7727562afa9e7d38716694f3622b8ab2a6534ca425c53cba3f645d68ba882089e30c8427853c9865a457a9e3c2eb0e95256e15c895a988f2e549798c46a78b0bac9da53c3856e2f5a97dc2eb221d13c697d84f109714f062d5910ca77f0cb473153bd81a20a7288ac6f922290a463a5910d0f5e0a4423953bb88aa398a9dcc2b715194ede1968db6a76b0adc54b53ab85d64eaa9d9c29122194ec603783a68f3b332467b93790de21e729d7ca971592044c4a853ad89a22f0a9d5c20d26b14ea606c8964a74f1a3c34985f8a74b17f411a83a2a747090469753a18ef61f229cfc68b05394db69b68820a73b130c98f539b8a0a495a9ccc2770d961cf22f1c35b0bc54e5e3618b009af3172c2e283551af14e5621e8e2ea7270eec85a82532723007c053538f8d52451a731c6b51cc54e3615b8a1ea61b4c3414e538b87ce479c2dc5389a2aa0a729c3c2b717494e163e785b50c0a47329c1c04501254e060f0857ea6ff1a7c8e650b58a5a42d264ac4c709a232529b9c6b5041a4d6414e868b0db611ca85dd37321764a140bc81ad035e076c085537d8f9e4b029bdc2eb056e27929bccaeb17ca08349bbc27705394dd603f910504c54dce0118252a25b44b414e536fa6de0a729b8c4270af54dbe3458476a6db1ebc23c536b856e2f929b4c2b714194bae36892eaa6cf0bb452e5365884e0f429b1c7a10f461ebc37f868308ed36fe6df8478a6c30cb4931535f8da617e29aec31d085e0f429adc6ab05c1290e2638a42a6b31bbc2c59357a27616d2318c6ef0b1618c29aac53507d6109c242845d08b60f5a301c6cf0c054d4e87d8485090e0c5c9a8c0ed00514d3e104829ca69b474c6999314a69713ec24253498d8a1b1c5da534792ca0ae458453458576273a9a1c3d7084e103a9a0cbe10572275a99fc5692297452c36e4d658a6a0d4c6b2533d856e2f4a99dc0bf02094ce635886b316b54cde3688e59188612e425d8465023d4cd60ed89da9b0320146c052eb8e2e4baa999ce35035d4cc69008b62a65f06140d7532d88a61f62990c02126414cae35c87150e254ca635385f8a64f372c686532588c600a2991c47908e20a648f9483f8f2220fa990c0a507ad4c7e36984b8a63b1b4425c531b856e2eea98cc7af10414c5e2328028a62b182c90053138d4e1a6c25c5311868e46a2987c3270b854c363458472a61718343395309a5fa11ca97fc6150b2a4bfa983c5890c0e39d293fc61524fd4c1630a91cea60714fc91b53018c42170a97fc6cf0bf13fc60898ff0a5fb037c06d8938a5f70c8401286d125f3047c26052f780520a2423286aca2bf1154692915f08e120464018810a5eb134423c52c7a58e058269bc2e51a6d372e35c8dcaa5e709dc8d252f18caa31fa977c6dd25db1b145a052eb8986458a974c44d0b014b9e3ec8830a5cb1ac435a8b32a5c7165430b85c499c7338c15b8bc68233014c08c52e190ae1b7296fc15d0726056a6d1c6b31b454b7630f85fca5b70adc50a52d9856e2e7a96bc2b71435266626589989b471bbc6d142d985ca0b626d1c58b1b450b6637982d8a5ab1b1c5844b158de61bbc58a52d189a2131459f52cf8dde2da295fc453234948ae058922aa44f1be4913482b843220aa40ec0bd1039393602a8e4c8a8f105c2a34cff816233fa661c1c319852fd62118bf48bd710dc2f541d5816207520cac6c5257d063e1748194817302e40c75225837e48928f5c52b23d520e60568838a07f114c81f4bf183822fc24b7c0ad12dd05c620d81708a9307142a4441d80ae1072966c52f1b3942de29690b69f4314a47d052a788264a9a946d12325194b2e3038e0a9aff14b46bf47dd8e2a1f72962c6f500421bdc05283d7005536363258d8ca30b1c548c25285a176023a93ec0450441472e1e983d108b60c5c245519d82aa078a85dc01904a542e62ef871ca16f05e429050b582f242ce28f90b18d560b8a84ac43f0acd422e27985849fef077c8fb4fa182f24aba7bfc7450f360f92713c0db2141344e27084849143121434e86e2901b13bc25d4227856249f2017c05f014a42cc02e9095005e177c85d85cd0cd500be01782272162017c859805b1fee016477d8135111613b427f8881093e15b2113c8a1005e203485c860d00b2016c7fb8efb026a2222017c05900be42c4859805d212a016c7fb8efb024e0ac40178fa102b2417405781b50542472c05091971a26089a450c8a100ba425402d8ff70562389c4634e298d5217fa713d0b100b2007400a80a500be20341d18efb00b63fdc02e9095005e3e8424082b1047e42cc2ca821b250a042c4628501093e156485b48a19efe38a4484908b043622b445082eb1c4d422e02c80a500be20341d1834721663bec010908b0062345485a83d1220f165c32585c49c53203448b90b89c4f203402c805d1c4e38a411f8209220d3dfe02c805f101a0e8c85c8efb01523dfc8ce8909122f183448b519d802a0d1c047480da162017c859805d212a016c7fb8059101a3bea858c05f00b20e9c30f891a9c7b38f4321480d8722))))) (q (q (q (ReplayFast.packedGroup 6 0x449c616514f9a1a342c6269127087e32c429f85669b63116468944f1a62213c429b86f90c9e10349758db105d6372c5784db18de2193c29b840d01121adc37c86ff0e961e8c3dc914f0a7e372c4938cb725fe36c46cd8beb01a208249bb52eb8112193c667890125d54c461a59311266a4d4499b82eb15de2b34558843f075a4d4c564938ba2724d5615d8950a6a714fc6c090f4a66f4c2499a86ef26a64d541d686b70e8a1e6c36b828b0a6e4cdc21f8e2f07ca071c03c81b101ea4de615d92a8a6ab30b489c82bb132d4d4e35b853f08ae444c9ed5351a78a193c2788537081a4c4437786b70e7e1d2c42c87b9229e4d4429f9308a6a34d4443388fca6a3022432793350dae4bfc2e193370c0a4c5469f86c726f14cd629b84c30996135c242848d08b203d44da531186961b8415d89daa60326e489c8c90a5d74bfc980527f89f2495a8a7c5370c9e453c206843d0ace130c242848d0d4e1aac0d091471b35252e15c894a8dc314dc07a84fb091918561a58ce515a60bac3778cbd09e21adc6b28ceb19d21b8461b8745075a1ea48e98ce10c2a1b3c93f87090dc91b8629b8ce919ca1bbc327879d229e103493f86e1087a33840d0865525d54bfe29b86a70b3616649a8848aa5d71d1439686710c0a4a0e2e1938f0b951b86246848b0dc2376a913c4510909449e22c84e3090913c627884310aad13c614584f0a047193c988479d8d76193c88a44f18a6e3e846219321224e13c491394070f3a0f4c1ea8427004e006c190831726a6122c27e886315de2b3456493af156214fc21f9022a44f13c49da8af089e3449c7d08c4309e21bbc35b83ab05d64a0ca03879d07a610cc97f87450e8e1ea440192ea8f3b14dc35d86f90c9e0d443ce87130b861b849aa8485091a103c0d09226a50713c489382eb1f421bbc35b83ab0e8a1bfc3a387a90f46200c94190f526694a0e7d08c430a6e0eac99b91d327160f540128321062e122c07a811f25060ad49545283976a4a0c5ef538b8c9e0d443ce85c90b8608249bc8277053a0adc0688db1196d4de630c8bdea66f2fa46878cb5057244e44ef5335999e4c2615b8bc0a5d74bac8e98cc521ea32aa975cccd21ea32d2893d12715a546f61d182330bf9449e27886ef0d6e0eac17587450f52449c9828ce923a63382893cceb1acb0adc5e647db857625c23cec6a71ac91dbe27e93f489e32bac3b784f10fb63214672938b0d6e1e746858cf7041a449c39f86810d0a299c06f829d0f3e1e843cb87af259616d47038d010c0a183465886d3239a3432893d38b22aa1f3c3f692cb14ce037c14e8e070d1609dc5d7847317b211841b8939c8f3b1dbc27887db190a4e2c35b8a6701be1e7285dc6f11991098e35b873f0e8a455417b829d04c601e489347db8ede339464291bd0fb60c846c1940909e242ec67b832d189946f6a048539237a05e41dd851f0d564e4412951bd87561dbc2788c850d6e33dc66486f10e7e1d1c8aa88031a4a05949bc80d101b64cd40d5461b8c36473a85dccc9075642d4a0784c309a24cdc68646e98c361ba285ac6f127751f6e1ea852d217642d2278c4f127161dbc35b83ab19ca4c246428d0b237a2bac5338d0d189a037c99387db0f361fb43a28e070d0632c49758472a64f10fc03f83e4a37b4e2c35b83ab09a22bac5338c4d01be10fc03f83e50fb61e6c3f691bd0e893dfe03f8f7ea6134c24295864f0df24dac993534ba37e0e8a984c4f10ede33949c5936b190a343466486b707561bc422a873f27fe1fb499b8e5909864c22278c76f09e24c7629690b5272642ea278c6b70756310c672936b263a0f546648aeb1a1a0bac9ff86d109e14c7635d86f90c9e14e438987171a19489e35386ab0642451c1ea864f0b9147fe03f8d608edf4c749138fa1271614a422d851f02ca0eac8ff876ea63b0d2c913852908b64c7424284f91a1947fe913845b23fe4c769138fa1271614a422d851f02ca0eac98e934b068a1dbe626876f14cd4d2e9c5848509864d2c15d940b19ee2bac4ed820d1cc213943628cb0a817183427d89c8a6970aec27d89d6a63b0d2c913852908b60adc15d934b12ed05660ac8306a44f1be41d58c4326d6489ca0583d5064219446728d0d263a5044a078cc8a8230bb41758dcb0a6e27baa07c6b727fd502e9b58ce5281647faa06c1cb232547fe8ff8d0ca8170eac34e940b198e471c5dd82b5136d502e22c86b728124ffaa02c8070faa454a913d22706a20c5c1ea522798860eac672922707aa0c8466486b7280a50261758aeaa80b1bc4a02522799ca489c664540788b24c72913c535244e1214a0482eb280d502627c8ae8a80f1bc462186b7075650163a3880321ea343498e8cb0a8071f5440352278a6a193c99086bd0d4e11742e485c307ae109c2078045011643ec91381f9034212343708d0ca8031b1c5f253ff8de21d2c3da90f519614ff631285c2a7f7085487d4d658a6a0d44245864f26421aa42cd832304a60f5c05f84271aca05fa9fcc19d02fd4fde4a582b915214fd607a848ca7170bb417589ee8edf1adc5758cf700fe08343b780d109160c9c1f3938b0f361a043a2476f8d6e06643b7877322aa1bfc342829ca7e7115c28853e385d608349f1531d89c64c729f8d1550d120a729f7c2eb15e14fb617589f2a7d709dc5f54d658a6a35940148317081e) (ReplayFast.packedGroup 6 0xd541f2852d268e076c2b5c1ab035a03c404743e586aa138c0b690b10a7a4c7467593ef23861adc0bc852d19161d2c3d58d0f18a210fc859856b098a071c65b81ad08c201e429183ab07c94c76271816d216214f41aa8d65278a05e435b852d09c64e1c268936b0dde464c0e391ee9c9339240d65285856e2f82859c749102605e42968e2f0ace071c29e81ad250a42ca8e1c6ef1a19440e2b388130fd6470a86fc43107a142c60bc852d263a14820f9c6ef0e9105b60b68b4b02da07cc5b748d5887a14f42b347bd8b2a50920f9c35502da2d545b487bd09a22c9c1d68b6d087e4d4c5a0934d16c60dc42ca861726be19a495c842d268e13bc86f40e1857211cc13f827d03e603823dec4e31669150606d90f682db0d540b68ccf27de150238dc371074d150699a85410f7a343426184550d6e1d2c3da8ceb098a506c0b28c5122264fac29e8cb70e362faa3dec5410d6e4cd43a587af08aa11cc06d80d1216a0c9c3da8d0d19d6506c0b2942104ea31441d6911321ea14f465b8beb13c213bc38dd1a52162341a2a0c4e3191505b6984835528464f140b6420b8e361ef419a416d82da35920fac5950b8d05b626884550de21adc0c382c50e961d1c39f82b7216a4f6c3d787b5064e0cbc194847301a2036c06a910302ca01cca10827512fa2a5c46a8be5075a444c87a853d0a822ed40b684ef0ece42c438f8d810416164c12181ed03e9440e22a910317c950961b8935ea1634e4c30b83710da617fc25c92a52161508e2719386a8434e4c8a382530b920064388941ca83f1154289541d811e06baa0dcd2518a20eb4686541988aa440aa0bc67f1cc550569c991470b8942ee37790baa77708742e54deb8b3616649dd48b18d8e1b0c5ce446b8b3608542e443558c9e0d549c98dea86ab193c235817906aa22c46f5c6251bd50d5629c864f003602241aa9310a82731b426b89a6a8234b5436e48b182ea05e42cd8599227e22c49dd43898712447a9c9c6a90b36094a235c46b272614e43278559068e503e21583bb08094e4e9c990b6a66310c42ac446b868e11aa990c4531cc54bfe0ed81ab1c3a0572977ce1d02c1449602d805902bd11ae32784e320464bfc23585070daa4bbc02c8625105111ae32792ff0a724c44235902303b61b54977912500b2016c990840502c2056c1cb81a10b861aa412952ff8b324ff2977c5390c9e4c442358089224a4eea6c0c6c70d862f7a235c6a70d5611ac2e48175228d138e1a584e2915b14fc9a98567075a20543ea88ac96071c8429f8d80915b2cec4af8b03115a449e22b9152a1db163432a86329f431b1c69f48ad968a14fc59d44e38a6e138c22d8fa102f21214291843109c2156230ac6690bf1138e271828109e3040415144e3915a14dc27184c3090a1a9c31086150e12170a271c8ad0a6e138c30284f90c2a12143848dda89c713c429b88ad224e2d5493d84e309f21884876527b969646f629f8b40915b14dc6d888ac963b46f44b048b18aae49ea456c4f10a6e4cc445880f501fe04045b78955115a1aac242862527f62c7497f860b0d521a7c355940b25de4d42a05c95d05722c0297fd0f9237b0ae458248ada66222c407f80ed115a502c9fd92ff0d761be435685c70daa0854014836b064a0f4c95c84272379502e45880f509e24cc40808b6f12aa502a456c4f1116203d4080933116de2554456940b8c0a2c729fdc05900be0294a0552ef86d617e4920d2b9064922b635388ad0b8e05948a3495592aa25642678b36963b2dbc5aa92ef10ae20145b48b4b164e45445a048ad91621a9c34e845109e2040407a933116aa2dbc4aa8b1d25de181445685c692ab135c265895491634cc429b848b0d562d0c0b282a311612d0e12981af163f006404748b189e214dc246848b0d4e11442619331281e171c58e8b6f0d3a130c456c8b1262a4fec92088ac963b215c4028b1d16862c7c8818b4ea81f18145aa8b6f163a4bbaa05c44f07454fee10a821d21f52c7642b880516d22d2c3909103163922c610e88b127f54cc629b864f266218942e185cb0d5216648a381a126214cc632784f10a6e123424584c308a21a9c355845d08be408c6cd85c3228e18141cb8165080a0eac990821716de4cc442b8b4b100a1452a03ce1d02b54ffe9a882e0a7eb253c2668ac6a7774d44014939d82ea094a9c7cacb0e422b1a9a8c287051200a29a1cc4325f14cd637886ef198d4c469a1840ca5d71b143638ba889e314dc278845b1f4205e429184310ab24bac6895305856e235a975c351229f0c5c1e847db856e1f6a271c5550a6e449c1ab83430aaa116429b913509c6121c0769125227e155a892c6bb0df20a1c2cd86ac914313f4892461589f2188445044f18c2a0d2c98884f1229e333c3b789bb056a2f023b7c5370edd453e35b8537229e130c242848d08b203d407f930525d60bac56484cd12a14bae261848508b21a9c22886f10e8e200c99a92eb196e23f488190fb02ca07e431085c6a66b14fc2669113132d4c1665884cd13b5453e29b914f05d62bac5788aef1562449c21f83ad26a62b228a7c6f10d6e14dc3a2874b0f521ee48a7933525d60eb49a89127196a474c9828caaa6a332dc89c89e1266f0ad45f553358de21d1c401873f0faa14dc29f90f508ae1c848c983ad02ca071c0d58b9501ea454c4cb52eb98a2)) (q (ReplayFast.packedGroup 6 0xa5e38b835522c6071c261919283fb1acc0fc8297259e2d045b48b0903ca2d2c93d84570e921d1c39f91130fee200c3f68b2703fa1c8429c81db27d609fe0b281aa83cb2d043668b690b1622ec45b92cf0d6614240bc93c508a21aac22d82e304a62cd412081e5098a398c6d18747221a0cb419583310f2209fc319871f083e1f441d942978d6607e41409303054605e406881012176467c649918f18c507e68b3815d03f20a3456e82eb16b90a360ae828122de4c0c14b8c3b054605e40ce8555047233046528bd7236a273a0fcd4271862467c0fc828c852f387409080230512094a146c6fd0df650242c5828d052e0bac5648ab1152e115c1d682770d9a456487a42978b162d045418b27075a43d440388090f9e1ea431a825b1c824b04193876f16690a36a1686fd0df60a341758ac9152e254422b82770d9a1ec48a9428d96822c9c22b83ad115a07f20fcd4271862467ca048539284e30c48cf855502ba50b40fc828d0527471c34e84fc851b07e40919431051a0bac54b82b512a10a365a08965099a13e481441f9a846162c37e86fb03f20a3414b82eb05260a6c7cd42979506096c41f861d1c310a36146823b1c310a361468b41166a1314282908c851b1bf437d82eb052e0a347cdcac9157e2a5c70384570d9a45ca590c6fd0df62d0458484570e421b34155915883f314e4a119431024607e47ee82951506096c30d883e83f350c4590914703f20a2493e9332964305940ba8e351f360a5c5a08b0912ca115c5905431a75e0bac5a08b0902262592a16c53f24f60bac564519f8aaa0a048b7930318760a8c0b28e1d04120344080819d0472467c6588be5236a276a8cfd42d0a7e1c8440387ed1c0e2e948cf89a6a85b317c65a89b521ee1fbc3cb92cb224232ac30291ce9863509c618942ca6c313149b0542f8c0a3862a16cacd05d62d2a618d427050230ec11c8c30a8570c9ca14c3ab080d30c614082a30202034461d820922de324c6648901178226ec63186cd099a044c22990a10fde1fa43cb87f52582448472084a718621814193835b22be0e8aa13c7170d7205740bc852d278a480c22886a70d560b8c129801f0ca24a9412081792606029c1dd90b7226610d430192e7a8464b9ca04d40916d1508e5b682eb15dd4b9e2c586fd0df620fc1758ae5152e1b2c32a827725ce18ca41fcb630c0e1954339883f0c65395e2668e5721e9508606882090549506e21f8e2ea82b134c59d5405841230eaa01cccd0e4232d2887d10f0e4113f607a84fd090d4fbe132807903594fae06880f51c0e2cd2319c58b0c654f1629681791b064cc69988522a7471bbc89d91faa7271e64411537d81e202240d743f787ee06b2738c7450b1639c295fc179257d4d661a286e0a5070064011810aa473044c36684570a7e1c848bfd4030949457e22380a687c70eb41f150b1a6fa1cfa59dc3ad065a4a448af87ef02ca1ea49d182e2964350143904b0384720e8a271c6b326b10d560d581ad0086042a0fecb4112ca2c2493d915282bb05740bc8b0306aa4a0c581815d09c642c41aa8179272614b435d86f916421b4472c84610aa21ab4291828903f92c86296871702f2156421885230d3a18843724b0382ba26460bc9302909321242b3495fa472159a456d40321e91e761d5917e85a3118c1b48324842f1b0c48d415d82ba1b5c9e2416d850237fa0aec15d132205b48e98b4e82db2644168879d0e2e05b4490821685a326446868cc90c42138c0ae8b0316422cbc5b2843f0e2e3864168895f1676134c4564b038c42138c140916f190a313468589db087e134c38b82d1187632c48a38165160526464c8815d23a62d2a10bc625042d26464c8815d23a62d524c8c9910f3a1c5c9e2499193224f160b691d3850245f21f2c3e521ed26460ae84e30c421c5c70c82d123a649ec59a8455164e2d045848965075a26428e9c71705021b9461d82a30dda1b3c8a380d1098605949e2880710121fb43d490e523a54dfe21883d29bd7086c2e3421f884e0f4a10bc2810c9e50540ba821f1bd6170c2e28341042d4d4e3f683e508e54c0e14092bfa28e1a42623d10f283d2d0e4018512843f03f410f82a487cb0344151415d89c60a2c1f293530e2e1e740ae81790a5a4dfc1298b430032008c70c810a83fb0f4400d810b283905760ae82eb09c60a2c1f2871726a64afc1688e1903fa2afa4c8d40521e907f65668ac9152e4c0c4a8415d89c60a2c1f29353257e057485d86b70e7e1fb43a488130e8e1fd438b879d19922644376415da176311c271828b07ca4d4c95f86b70e8e1cfc40187ed02ba4e4c8e692570d3e451c12982e30b8e07f484ac393047d057638b82d10f3a05940ae93c518c5057638b82d11c3a0594a0c8c931c4e381c06889bb0a0a076c0ae4c4789c60a2c1f293530e2e1e7462687170f3a473c85d8c4705d62ac2623cc2518621adc22a8c4690931ee442449d7808e06ba4c8c4c305a214144c893eb08aa11cc06d89af13ae14fc84a53eb973e31644d08c1f88ae14fc8a94991983e2e3c613930313214f163908c2d2832317a8e9cc2518c631fc64483ad23a54e1e1a785c6a57f1adc1aa84e318da33945698bcd0dde0bac13b8623239a1b443678c9d257e33829a9c62106a94c7632a8ce0a50718843278347250542ce1a3840486ab0f945b7816d02f2) (q (ReplayFast.packedGroup 6 0x3592450c5a1045a17fa2a0c4c7193913c60bc82e085370c9c9134297852e03845aa8dff138a0ae45e6429781c206245a984f104c50386450829b0a82135c265829701c222dc564913912a122de35988b68a831504450c29726d60a6a3eac94305722a1a2a0c297053622840c480e10a8244e49bc454181c214dc14b8541053622843ea80f503b606ac0b28da50de2142435982eb27561d2c30687b528051f5614b854105364d5435982eb056e4eac3068bb50de21cfc3ea853f08ae1b1425291930262277a14bc29b052e135c45080e1164244e44b24b2189962d0214bc8a1052e2da257dc27f0e410a5e2a0829b1142038457d853703b603d40d58165227246f4976858b0de22d045b68457052e18345908d3e95f722849a3829a92af0ae44b048b78db64eaa2a0c957116e1504984829a92af228445b854101c244e44ab829b05722bea45bc8a10536038445b8bbfa6122d2a5ddc4cb25a22ca25cfc4030e2526de26584d115650a6e450818904c60a6c89c88bb97d627843d4c2b516dd0a6e45d818911420a6c4db8b6f02ca32dc28484570f5126de284914705c6155465b8b6f15e22fac952853f041a04944d0d08905623f7245dc2630312228445d854116922efc24782b5260115060bc854104a522ee0c48263199e22de22d93c4914313c407043e5936e0ae45dd433189c23682195c213043200a20f2c9a105722e7a070c26311420f940f28dfb2176134435881870b16369469293ab169622dc45d8b0928221154363885710aa4f2c39e87eb06560cc407041e587ca098c0bc82e304a6007c102854103ca37ee5f28da3856e2da20f2d3c50d3a1144952824104c61ac46d18da527562c240f292e7014e187c1b785fe9b4b4ed45414da384c634963068cc996da264615b8be887cb228413189911bfe0f945f282b913b50f966ff84d11992307c348820922421c0441086c70f5e0f944be4cc99bfe1834618cbe90572277a60fc9bb05722f02450c263279e32146ff89a7174a135c41fc6c7107e5014380483f8c1a3222131c18902ba33f40c48ceb0312098c57845419afe15449c84263907e2284131818904ea1aac35991c3124e2dbc686854105d608340bc852d0a461bfc3b787a318a20a7414680db2551098e41f88a10312098c2a0c6b323862dbc6868ccf05d608342c584550dfe1cfc3d187ed0a8227840ed8beb04ee187414e8cb701a22ebe2778da484c7470c0bc852d05c609045b78beb05d6098a575c371073d22864508acd831233aa450c83f1322062445049a988c6167c9eb48ad865a4db496048a1850234346678c3b228e08241408dff13c25054628892722be0a8c0b28539034222843f787e90f2e200c720942b1a49228606880f321ee278241fc189191520c615b8b38905f01bc1d2480988aa4d4a319c6b31cee19cc420881b105e448412d86328f630adc5d747a9a66a1acc3d4858b15d2331c175910e8f531ec4175938f0f522a523d8c73f0e9618743da8721177d1ea630e88068edf1acc37790b08e031b7488491208dcf135426389a88d9f1b7442b863590361fac890942108e5180e3668113052d0ece22b8297a2fe144a0fed3191c8106260c4815d19b207f40c48ce483fb459c0c481fd07661bbc2c586b3197a2b4c5aa82970acf0bac39f43b383120a048b78c3b054608240688101193a33a44e28c6d21421fbc3cb9121259618148e78ce08537008c9ce4297979a327431a8b548527022494a41fd83fa35fc29e85510ada029a146c52d02f20efc9be935083fb14b40bc858b0dde1acc0c486b902ba1c5c9819203278a194422886a70d560b8c1298241254a007c05383bb216e10e421a860303fa18cc5e68c9d16aa187441841fda63a33a20fcc7170dcd06268b381f902ba061c16281fd051a0a4c85d8ca5198233dc5ae8bd708ae14fc35b82770e921d1c8d287f7100633c48a987210d9e273c0c491c718ed0a4e0fe828d03f21c5c35c815d02f214b49e2920308a21a9c355865105c6094c9529391077642dc21c84350c0633dc5ae8bd719e21bbc35b92f284c7083413b826283fb07f40fc8297053614dc14983b289fb0ad44dd43b3a1761acc3a483b30fee33246588be5183e276a149c53705250ece2c586b30e2e1d243a2873f0fee1e5c27e83b308ae14fc2b3861d152e25f49d586051141159e8a98a9717d20834965870117bd0ece56483b3176913f65668bc10767083413b93850d3a4f5214dc2c521761acc0c387470e7e200c3f6829b199232c464287210a7e1d540c4429b8d661d1417b874710061d243fb873f030e162c14d83b309fa049c0ed86fd08aa507c889816503122b24616820d0a724fba0c4c73f0fda1d2440984c51c0e464c2b38189036602cc92346fd98be2e9431ac4570c3913f63f684fd08aa15044da897d0c3b09dc36687d889fb317c5d29127134d0a6e2c586b30e7e1fb414d83b30a7e2b24a1793aa8767324c5e08c6304ee1b34996429b853614fc4da854118bd0a6e6498c630eaa26ea14bc1fd03f205749e284510d3a1a9c355845b08d205e4129801f05c64a948a386b90e2e14b490186b30ca2029c1dd90b70a7a10e421a8603052e2bac6588be5190a340410682770d9a48dc2628589221a276c2828dfa852f1acc377871705161cfc3f6829703b6458c8e681ab09861814068847327a1) (ReplayFast.packedGroup 6 0x2ace55984cf1285068e6ec81a28bf71b4c2fd43fb86d20e9a0fecabd158e13244a741e58df2038429981e50d7a1c64389865101c213cc37c80e10a661af438c871303be16141fd83ff090a06b422d845903f920fe08f84bc8afb1b1c5f4456b9c3a06aa289c6090c1a2d7a0d1c533068a11348bb848d08ba144c384840f080a068c89b857c8a2714cc2c2857b034644dc20344a582f2148a0fec5330e12338c29981fd033a15fa1fbc69f22c50fd622683a087cb0eb461541fd891a0fec2bd41e583fa038438c81df0a2614cc37c81e50ad65004403860d0dba215c3f5880507ca1aac34b87130ca20fdc5a2845508e6034425243e5900e0fd485d83e4900f4a145b243e5a8021834a048d3e83cb07f407087190a2614cc37c86bf0502363c6ff8651165e50040f283e508aa4d4c40384a501a211cc3d7885f0dba18349a044a58e32077c29981ab0362059473f8b4887cb37fc1f241e5850237fc0f241fd8df20384299871903fa1a5c38982810d56077c289865107ee4f3c6d286b3177e12949d586cf8c1a2642252c3d9094a2c22301c45508a6323a0fec1fd0a2636941fa93cf01c22efc30186b3161234949d5460396760adc252c71903be14cc593844d029e2d347fb8965168214f425243f582f22cbc7cd41fda57e038429986f90e32363c2898651107e038438c81df0a660fd45e084550c06233c367880703f9180e30186c5169a2ed21fac83f1bfe038429986c7183e11543019353100e0ae444481fd987608248a382a303fa05940d0832707ea145260fcdff183d20fe41f8ba496cf0dc427383a4968b4c6c5a24aeb89ce2baa5a7c6c51a7d2c7e3778c8490130cac61d46cf90122ef2301c60d0d9d144e2898b1f0d2e038429986f90c061944695460381c214cc30181df0e322d362739182969314cc38983ff23ed180e34b86ab01c214cc37c81df0e321c4c30183f782f20fdc2914b1f81c21a7c5a645138d66038429986f9163e3d7c5a78d7f18464cd42898c4b198e0cb494887ed0e322ba43288d8f0e7e0bac5b3451381c22c7c7af8b4f1afe308c38c81df266a1acc29986f909ce15fc328853d1b1e3e6c0b28b4908aa2cec2898aaf25f62c925a4cacb185e2d24175820d0edd308e58f8f5f169e03846bf85330df2320c6118c61075a176438c84e7089619441e98e5b0e2535fe2a58d7e9ebf3d7c58f4fdd95da08345b54f5f81c211342ecc71903be14cc2ec41fd83fa4a425a7d18501c12c7e5a78f5f1fba2c7c6868ccf1676314258fc0e1169e077c2998179163d3f765a78f5f19153e6e07081df0a662c7e1298b1f03593d7e07085330df219449954b4f969e2cbc3014b4396861d1a6fdc06f0a020ea2301c0e10e32077c2998cb71916333c2268ff70b0a14f428089e117d6129622986cd0226180c25281650fee06ac3f58f5e9a274e4c1324b4f81c214cc5a74ce38ab611242c243f587ea50a25a7c1df0e2a13fc8c14b4d8e2a4622597c0e102f2094c00f80a70776153485b414f889a053a45bc4552799229622a845718b920c630386550c650fd622480a683130adc5a6415d8a6e121a070c0e102ba0fd40c48281052d1f664188baa8f3f1e7c9f48afe8f3f0adc4ad43f581c205740c4829702ba03840c48dff17ae0d5615c89ce852f4f0c5ae4263899631520c4c15d01c2062467e41af856a2732070c18901c20a040d7826319c62d3a131c35507ea098c29b81af01c209d435582972771098e13181af01c209d41aa93b90b161bbc359820d05d60adc9d5874b0e8a1d1c39f8b990db21ebc3cb873d22aa47cc9b94355835e03841408b54835f06bc1aa936b035e062468646fd81ea45122b5d2d9165d0d5607081af05022da20d7c0e104ea1aac1fa86fd06aa06bc45b938a835f0d540d783f501c20a0413a8da50b161bbc35982eb056e4eac36c9309221a11545d243558dfa15ac89c83548ad70fd4070828115f606bc1fa80e1050209d42c586ef0d662d2c5848b3508aa1b1c6fd435587ea03841409346851b4dfc9a141af8dfa0fd407082750d5605e42968d7f0a46154414681af01a20d5489c852d26aa0834175829d0f3e1e5c72083271a250d561409139268d0a360bc852d01c21aac29186fd1afe154429e83f50d3e1f641aa84c309ae134492a89a703b60a342b5435582f214b4377828105120d540ed81ab01a24ed413a86b3041a0bac525435586aa071c7cd88a5014d3e6e37786b305d6464a5ddc2b7057625aa57dc4d116691f66070828107ea4d1c296817903b606ac07881ad0d56148c14088b9051a023a37ec3f501c20a0413a86ab0fb21bf445b8da48dfb1f6407086ab278a0fd414082751b4a162c37786b305d64c249d5873f0db2443422a86fc8fb3038414086ab278a2eec1fa858b0dde09d43598b4b0a6e4bb45a08457268e1f6407a81db100e2bea5ddc0e107ea0a0413a81891776162c37792ed0d662d0459a84531bf7213442b86dd159b18345b643f587ea098c07082750d56062457888b78a6e0a5a1fac0e1050206245b742978b161bbc35993e2835f14dc24581af07ea472a070c0e119ca22dc6fd9139159a03843ed82969bf722dc566829701c237ea70cd1e1036137ee9dc820d056e37ec3068bc89bf74bac29b87010fb6130c07a92fe959b03845664c9d8da61ab4590c59f255522de131829701c2)))) (q (q (ReplayFast.packedGroup 6 0x72605581c91d6e40547f5902b203a00b496f41c9815601c43c18ebb1d623aac7548eb30bae099c188841b06c21f1c8ed876323be072426e478381561e0a0c5c1c70e3215fc0c580ab0aba3ee48a7880f1f3e3a8c3c1c14510e21e0c26e4fb98e32071c2bf818b0aba3ee48a7c05b00f53ee64078f9f0db63ef27cfc0ab026648da088c55d01560ff40c9804b09023e7c08888750a5e1c640e3857f0856062c0c3838d249221c439b92710ec611b424b8fb9229e3ef27cfc187024e4cec7cf52498a5e1c640e3857f08564924938c0bf092e4bea924c4971d45044643a81c703261204025818707fa15742368111249202fc97d44d9892a1362924c1b50222012c0c580ab1f3e203c0eb877923fa1f1443884d9092a0ddc7605237a4e21de48fe87c510e2136424a8ec0a29f1b6c26e4f9f8316061c0938105017a3e7c40750a38622106c1b04f9f828a04cc751480f81563b147dc802d036a04bc40781d68327064c749c4f3257511ee106932c8327071c05583fd21ba448c0c9818b030e01e438c852f0aba11ec22f857f0a323a4c7cf802d028a492439b875924e2048485150dd89ee058a844c0c902493d9e213914e90eb071c38c9236825304f40e38f2521b9038e77a8874816f01d40398f66806b02dc0da8129032600d407181d6973f0ab47eb43fd8a5e1c640e383fc8a1f0ac484443fd871e0e4c2c24047808e0ff4047850f173d4e16062812099a301040854c6f99a231bc2688cee859310bc18e82c8a6ff1754918878f0f12183a108c5d704220d829becd1f06c2002e00580110ff14dce2128660a6e30f0c68d536b817a04829adc54d26e214729aac53f0ad14d0e026835d04414d0620984428e2b013411044e98e2a13a2372c21b18761a7c35486e50e12171299cce7f0052039c151533580de491a999c59f06e617fa996c60d1cc31acc730867d0cf64d5a559c0fb09f612224a1cab3128e13444a14dcb957a2b44269894e9567135c26a8ab483fb2acc0fe483d8dea19346e542bf855a49ec41e82bea657187c11f531d879614721f8c3f1089d39c63598e70a4bf014492f4e2d863a310c716859d05914c6e20d831106bd081612a8251040a1902416c1c310594c1631e86689a87192c3128d429bcb192c2cb86251bc94abe29492aea6070d141d0530190324fea96ec0a91a29459602f805d25b92efe17f815a91732efc45c930122c94b7e2eb8d14a38f0ad44695165911a249c28286df120e016c02c91c702be4b7c8b2888d099a449a8b2d16511f54b7e02d805902be4b7c44084d7224d4b7e02d805902be132c893888ca38f4b7c45c86df238e2234980c2b511ad471e8e39305124d4bfe0bc935aa5f7058408252f38846079c3fe52ed875619026a5c5371a95237637986ef11b94bae0b487208dfb14dc37e5295856e0aec43d46df91724c1436f525b89f636ea84bc8cf087e230236fc6df117142261579096a00f401c49146dfa5da249c975869d258a008400e8015003e15b492d92950dbe2404282810b111a3bd40f1852d191e372c97983f32112192c1ac52f380be01641d183ef27f54a5646b805b00b2007400a82b5111a4a549635007887e238a7f0c05f00ba016c8038fe10bbe3fea976d27f124d3fb615782ad1fd94bae36892e7977e249a96cc01d002a4b62972c10d02bd4b7e02d8059003a0054086810b03b6058296cc161252b4a540af52c185de44ea95fc4e124b94ade10d823ea50b13ec94252b18de609e439e52ab8de634fa94cc2750e794a560ed810c8e5f1cbc36e52858696375293ec34b2351241624788e711de131448244e98da213a2252c52d09493fde38c8ff69b37193c6cd51eb8c9a47aa0bbc52d02ed37562948dd4a3831adc99c414d817a05328d2c6ef2349385602991c088131c6470a440788121c44203527b855a4ac23fec5df0ffa48ba934c6b30e91491e1b884ef074d39763598e5ca46f14bc845522781b235aa274c4e90dc54836279857ea3e71b1426786dca37b170c9ec91d0a36b0a14151519f89ee4aea8c7c6f305d21d228b0c45501b211cc8b0818ea31313dc9c051858d3a1a7c0675137a6a200a4072817508ca44da8c1c5990686170a600c52d180145fea0381a8a2e713ac93445f38be61ab28b7c1df181d456622a8476980330040534e35836206b405f8e34a2a7012c085514588c60c9289bc11d019d307e95b8c1e85b3091416c4751a7ea2b42071c75101c5304e37986ef18252fee37886f317f5308e1a1845d0915021e043825082ef05dc61142d7848a0b5a41cc0391071449e94c813f025a3ada648c0c5023d0f9664883e5195d444e0d6920d0361443e18b8028a2070b9c1728a82a1ef1aac15150f58d6e4b92858d2551c753e6e7cd8af09c9f127c72750a1a4f62d52844c52d191e147c1e88177227d0c5618a8e7e9f3734341228c189ebf03ac0144e7f85060a1401443fd808e0ff272dc11d02b5374675d849f1e31067e0cf81a102c5369608f84ba9203241c480853f11f9363e07982a69aff360436e49bb9376338e29f89b48183030406186ac998f1ad48814c8f8a5a1472625c0c70979308e234851e983f1b0c6554bbfa60a22e25b2c5331a552d3600a802100b2017c1ac83a49693038429981e509861c646e84b45886a0e9a59dc4cf13452cbe0d092de95672acc26384d51289) (ReplayFast.packedGroup 6 0x3d348ea931b0922127c7a58f350b9a00c49e587370eb23a7c0aa8f3903af02c40a181d68e4f104c18683b48c233d1c1cec31106c10c4e1578f34842308d41898f4b04220e1c7a24211873a08f47a78059242208447a445f1a4223d22189c39d06263d2402c921086270e7411e8f4f00b217c41898f44873b0e741c98f4b047a3d3c1c7837d1e9217c47a2439d847a3d3c79e8f51073a08e49bf439d9e8608f47a78f3d0baa19bc7a482391e7648dc918878f0f6e1e243088f4b073a3d341c184251e8a0c2c39346118db618429bfcf3b246e4dfa5fbc437270900262eb85d51e8a0c4c7a84007800e00245fb53cd86f23d2a097c127025e047c79a53ab891e127c9e651a18c52096208bc00f0022045c8d08224801b1f1c3e49143232e045c0068224a70b01640534e2190163882393c3610bae4eaa1cec059070e0e647a28f49073a3d3c899872682af06d40d98f351e6e055c2569384a7a30d842eb8f4ea79f00c468a53cd824a3cd2111c00d04454f2e0588066a7434e841b042118be23d2c1c98f430616105411c8f3b246e00f410893ab846a3cf2393c5f11e960e4c7a1830b1ea219bc11c93aa8be301649e583111e8e4ab420a8f510ba617c41b1848f092a1c9c79a45f18cde174c2f853cba7963d442e98e1f0cde17c63e4877b0be14f2e20a93cb06be12542488f351e9a10e424b53cb8f92465c11c8f3b046a3cf493d93b985fe3d029d5c5d3246e387c9d0d3a10c1d1f4618881710fa2476c70f45178862145a93bc07524ed391e0628e46a4a3177c21191db240a0d847e7c011245d3d9e137837687d70fac7b34d7b80ee104c6bd4d918cde349e3f38f489a43348469381351b2134860a181311a413b5e9288ed7026a3f3a928c14924a147e65788ad309a22afa6e5c0af23f1250e4a18dcaa40f481c4bd53a9a416269a9a0c53908093f1e0a181351f8d3e969a08fa507be3d229a0c3e107b63d1a3fdc0b10ff6400a959c41525654bf602683588fbf02a43ef524b80960432801c3db26810d7635d86bd00320d726f6c0b1249649146f64fed9fda400a905d2fd27522822792cfd32416416274ac3c30c8904a679281291d294e7677e866d1ded4e4e19390b4a7230d1c8a74753868e1d4a9c7c6b123254e2e21f856ea5f7114c2638472a5bf0d2c6d8528f8a5e13cc6d44d6985ce38ba0c7cd69031d18c63598630a50f1a7c35485f887d301fc1f452718bae3c6a924c6a90b8d38a634f8e28a46f3cec2d88f429ce3194c738520d88c214928f3c1311da135e63278d78a29f193c2e1511d81d20474272815ea23314d41a892871b35346e012846702fa346a884d3e723f54376014817b27fd42de358860b1ced422e177874883af158c0dc81d6a03b0ef42024fb9938610fc4ca4e09877a19026cfc2b7179d2eee88492ca93a318244e84b5781be2eea289c51316ae182c5ac4d999b3238241588d9e9b330abc1568d989f5f10c421c86409f3f0fa48f385ba9f33077c2bf47e38fc601a27c8c5891ce93c66058924491cf239c47d4c6798ce135c4cf49bd89a213544de4eb7947e036c5034eab89a213544e04e9f823e3a6e011822e98f731cc3048c7a9d231a3c34a836d097210ac1d34dc98d1e1a5402d805f097936de0ed8162935713544d549bb9376271228bc3210a2e0f5a695c0c1005131f60878d1a94ab36dc97049d38c3e4d7a498c53506a2121243ac3c3216d21c6028805300ae3ac2437c1bb03663a92427c7110359203e3068a54807f00fc04747fd808a023a3c1d1230a5e137c02584848ec7115c88e47538c9e172a375c0bf0186147a2b8c5370915137632593fc89b332a44e984c918f90ff61df832486ef108c85c42038152019a0e4c5350919062e334884f0cd506067a18f3d1e8a018e21181e706161ff2027c4230ff900d61fe80350902018c02781478262050c0a38eb6828b008c08241338176045a027c1330aba013c05581d90ef247f403181c70e3214bc01a84810b0a0ff41a5838d06ee21c40b0855d03b21de43e281c70a5e476c38c8585028a2224880414588da15740a281c70e3214bc2c28181110a44020c0c60d0c0e137478a90a31e3d051675d8f2d09b23c62099c55d009e02ac0ec877923fa018c2978719038e00d4240857f0b0a0ff403c86bd07d644647b386f70a96146c0d6813312620514499838d06ee1f744388935126e183475d8f2d092a3c620a2c64b1a5504ee06081048267071c01a848100c60ff40b04063838e00d402d87190a5e12046e4403580c604f401a40b985ba060201ac0ab07fa013c03c916f00c611b42ae80350266071c86e871903b21de43a980b909e614bc2c2857f0316072475141338aba02ac031804f027607643bc91fd10e1018e0e387190a5e422c38c83fd009e01e48b781c721ba04cc297802d241a018c0e387190ae207240c58f991f2205144374063836a04bc0314133a246071c1018571039204cc1bb8e9a840714bc90641339d3e3a44099849512610726891852f0ae2121c22f8120831714bc0c54193840609420c5c57f0a32121a088c1b71f5d013e0e38719060e14bc38c81c7032612042bf811101de03ec43a842b030e0ff42ae846d06960e341bb818b1c8e05fc94780a7174e125c375804f111a235c489892511fa044c30684cf2055013e02e804f0392222c469811311f5)) (q (ReplayFast.packedGroup 6 0x10d421784371e9a3d1c7a881bf0a1a3474317874f0e6204dc1264171822a3cf4064811b1e7e07ac2088055018a3cdc039809b016a35546ac81711ea210e42198f4d1e8e06fc05191df0ff21da48ed85db0bc2489498d82cd05aa49620b8c1eb0822031479b809b245e177c3c792770f6e06fc17a8f4d062210c47a340c982e23d0408a80c501924f540f88f490856109c29281cd1d0202bc169c2ff1e71073679b93d51e92109c7a3842b1e9a14342148f51042206a40e6839b0bf907361088f391e7a4f547a484291e8a177c52481cd089632e208dc411022a3cf40628f370136046c0df81b31e9a3ce421c843504223d447a290b91d01046e20881151e7a01540628f3700e6026c051874d23be1d3c3b4919723b604dc08d8f5105a610bc7a285df1f9e0bd6208836085a7031479b80730136104408a8f3d00aa028c3b4874f026e046c7a891df23b602d40118f4705ea0964162922505a50bd67a38f51082201cc04d80550e9e04dc8ef91fd23b618a4126850d05a73d3421a8f450bbe0e72126c411076e0c441868f451e860df41bc8e81248a499a08dc411016a008c21b843908663d147a68f470a1a4894188811a82e3045479e8055018a3cdc03980c7013602d401182f3037a05c40f8824d0ed22fe42088437087210cc3a78f451e9a3d1c09b850d244a0c44169841f076d09360b881f1018a3cdc0de81151e7a0154039809b003a1cd405141f1803a4f542f84171818a3cdc0de82f3022a3cf4063809b016a00740118f5103e24f540538f49085210ac2138f451e9a3d1c2ef850d049a12447a582f5106e1f4c9b98171083f18a431f8f3e85eb4f547a4842b1e9a109c7a3850d01321da43b2816f0a8a061c2ae81cd233a3ce2126ce5324be15220f8cf51018a3cdc0de81151e7a0154039809b049a107c3a680a323be465c3b291db05ea123c2128f450bbe0d9400881f0884b123c0628f37037a007425a84af1e9a3d2c2a485470a1214347a48f4722be12fa17ac0c51e6e01cc04d81bd022a3cf402a841f0e9e04dc3a6877f084a3d3417a85df0baa3d147a782c907023d1c1bd8f490a1a4a9c7a142f581364dcc31482f4884b045479e8055018a3cdc039809b037a107c8ef91db0e9a465c0128b0f1e8a177c156822b90a608aa20fc0c7018a1094211841f1e9a3d147a384b1059109367a881151e7a0154062801d0b9a093436982f50cb6104421284191e9a3d2488085588cb718a42e68f511e6e06f4039809b0e9a1dfc33042f5818a3cdc17981151e7a031c011863f1e7e0ab417a424d8b9a3d440628f37037a0bcc08a8f3d00aa0324063809b0046356c6ab86ad0b3a18fc79f81eb05a6196c126862f1e8e49dc012801d082210641e8915f1e91196e039809b016a1e4c8f18769247a05cc211841f0a123d146218f468c7f0b8412c42f5a4420bd43c544a1884608d474082370942174c7a741158192031c0118d5b1aae08bc08a8f450be717bc2fb86ac822b355c6ad80c9018e008c117809d1ea217340628f3701360d6c5fc85f3022a06fc7a684310c7d17ce21180b500464f547a48427085608dc7a38f4d1e9e0c4428683610fa21f0c79f91ad11c2489408dc3b7058a468208acd571ab6027408a8e811ea2108c2e68073094104561ad93ee814320b408a811b1e9a123c24a85591e9615cc9bf409b81423d4404d8231046a08dc79d8e811e9e500c32d8f48814317cc04d80970046194c050863f9e8e3d1411782310b9a4fbc79d93cf1d0102861358f3f04e23d0432985f31e8a028404d8023045e08c49f782371e763a047a7863f0cb6348c8c28f4907ce125a2f9c01d0be61e347a3471f93023d222f9c3ab0142026c0128017003a008c6ad8d57045e38cc2ce8cbb0bd217dc7a88d8d0c9219347a7825126a236443f38231046a1ab47a48f3b1d0243ec01887fb06b23d0a050c09b01423d4413592a51e7d17b67a692251e8d028604d8023045e2fe421b8f4508663d1c18884391e9a026c05080b5004a005c00e8d5b1aae17341b087c3235a17b41629351244a02740668f368bdb008c12c8f3f04d20bf47a0409d8bda17ca04dcbf91e7a09b47a082fd04de3d442198f47086e3d1418884391e9a0074a038f4904ce3cfc1368f410142027404d80b5004a005c162935105ba3cdc28692250ece1db48ed8137076e4a9c3148f43228e3cec0f3871f00623a041ca93d0a80f09bc9088f50a48b05247a54fa580be157c9ea8149248a1cec3c08fa50f1b10bc053465f8baa09bc112878f0f1a197aa01c2371e9e4b0c21b83e71e894ffe01893fd84623cea9fac41904e2477a959c4230bbe0d827d2d3d5087a3d1c7d28413088106069ea8f3d1e8a079c917878f0f02084479c8181256619bc1ca8f4e800b1e3c8d787b70e620d840028068a7df08f411a85fca7d73d3c1f38f3aa7d34fa411b8f3ca7d317342ef88511ea14f9e0e082a0a7ab02c405993d4a7c70e047a253d59e720844740537f82623ce292fc7650f8d48de09a8f3486c7127c1b1465f84de104432f4d2f8ba61f8c1b147d78162497a32dc09725861f9c21684271e8a3d447a385d3046a3a0411893cf1e750f9e20a803127961cec3c087390ef61cc43df91ab016248dc7a8866f0ba6387c221860f23aa0c2c1f387d70f22196c32f826b1a5d48de01893cb0e6246ac21984391e8e) (q (ReplayFast.packedGroup 6 0xe147a580091f4a3a0202acf4f012e3d442ef93e28017046c000c0091d0200040058f3d00ba4b0c1188f3b00aa3d142e98f512422031202ac0091d0202741be400b800217542eb8f5102ce3d12000c00b000201740048e811e7a016c79a813505622efc43d400180123a0402e8f3d00b6000479a8f4104da4f9a005c0551ea2002c0508f3c8017002c02a8f5100123a0400392c306de3d1405a8f49084e3d1c1888e1f0f6e1cec1188f3b006203240348067000102d69ea80c927f9002e0048e81016a3cf496182311e76002c0648f450fce02747a4400b80123a04000800b024e3a7a064c0091d0200c468a8f47084e03161f38f48816b01547a880a1814e09bc0048e810822028438e8f450fce10d42178f491e9a3d1c3378d7b0cbe06fc0e281eb1e6e3d0479f82dd1c86079c79d40a180123a0400380010016019e093811e80ab002474092111e92029c2198f47086e3d148ea87b70e76476c03b84391e9a10449ea80551e7a019c00493ff1d0101560048e81000e39349338f41025e0b4a004c00927aa3d241c193851e8a08e479d82351e7a08f47a7805900124f547a492111ea21754918878f0f6e02642138610801308d479e823d1e9e084479c8059000e4e142088055013e501c137826d04ce3d247a88f411e7e2fdc050843900123d147a38f4d0622158c1b087c70eca4eac2a1850d1a463cda02ac23d1e9e4e1420882351e7a084479c80551ea22fdc21c8f451e9a175c0dc937c80ab08f47a79385082208d479e805504723cec1088f390baa48c490280b523be06e47a6842b02ae10d47a481811e9502d67a78f3d0baa194c03b891d1e8e10bc2fe40a188664e1204ec09d1e9a105c9ea82311e7600c49618437085e3d447a382371e9e19bc03387fb0e763d0c3c084450abe4f3204ec4352585026e2cb85c8812f3d3c02985e51e8a179c79e839b1d0217341c68f430eba218479a4053885a19aa005c05b015e3ce49ea8f490132025c90887e700f6002c7a88f451e9a1f242e99197001a34bc0018031044a3cec1188f3c801b001c2478491024205547a54001a7aa3d243f38f450132025c79a92370002127c7a6807b00ba3cf42eb82b1000a08a2000d2371e6a4f547a487e71e8a026404a809700023d3403d805d1e7a175c08b800d06c1000691b8f3527aa3d243f38f4501320004005836300ba175c79e40018f8e1edc8a1873b25160004034400ba7aa3d249088f510fce029c7a284271c3e0c447a34007804a04547a280a11e6e001c2088421083610547a68f471e92146c1e7844d2541001e0058f51000e3d3400e91328017001c7a681151e8a032c79e85df013a014c0628f350136002c0da80c91e71014e0038f4d013a04547a280c51e6a12547a5848f01963cf40038f4d0136014c0da8f390422033474083771ea1014e0628f3501963cf415881151e8a031479a84951e96123c0038f4d013602d40298f51026e03349bf8e1480a7032c79e81151e8a031479a80530136177c0bd91df23b64814115417b800e3d3400e80771e8e05c621880a68197032c11a8e81022a3d1400e8231046e4fac05340cf836a07040b940cd88723952065c007039a3d3204ec01d27aa029c2158f48800f028479b80cd019604547a280c51e6a008c6ad8d57093e001c79e822f013a3d441188237046a3cec7a78e81006204d4697400785ea04547a281711ea2177c0628f350386127c04d80b5019e001c8fa4171818a3cd40e181151e8a127c04d80b503e204dc8fa8171056605ce9dc8f38826f028479b8025004601d403b8f3f026e3d1a0b8c1f1018a3cd40e181151e8a127c04d80b50262388a09bc4330c7a09640bd83d68017347c0058364814304dc7a880a11e7a031479a81bb013607c40b8938505423a020b8c1371ea2031479a81bb00e604547a280530136104421984390e9e3d1c7a687b70622127c1af4137822a3d140508f3d0bbe031479a81370562033a09bc0c51e6a028479e82b1022a3d1421180c51e6a06ec04d807300a61d3c3db874d232e028479e85df0455033e08a8f45018a3cd405a801d27aa029c7a4842b084e3d346618f4681433a6c0b28137018a3cd40dd8073022a3d1404d80a11e9208c425082351e763d44a018e8081430594050813700e604547a280c51e6a026c00e807b2422029c7a680cf0822393c1cd82ff025104de08a80c503e208dc06740a18142046e11b8f4e81433d0400e8735018a04540b28605019e07c479a81bb00e63d14029809b016a028c8a1811b105a3d3421c80a0819f461494385f90d4e033a08ac137022a046c7a04115818a3cd4029824d1aae356c0b882d51e7a0c4c79b81bb013601cc1ce874d0efe48f48d685e91e9e17d47a885f70bde173405a8025002e00740118d9105fa0b149a892f70be611a40b9865d022a18a4621855b0bd90e7600e93d50e3d0df62148f488627032c06685f285eb03141588f3485ab031479a82b1026d09362088bf8839b3d2400e807a82e304dc0628f35004608bc1588f3c826f031479a8053013602d43158411086a10bc21484371e9a3d1c7a48f51038601dc9ea874f23ea1e042498f4b06f20e147a18f4f0cde400a08dc0c50625045621a842f1e9a14347a340c5803a031405340c984220ddc74040c5822a3cf4064811b1e7e104402a80c51e6e01cc04d81711e8a) (ReplayFast.packedGroup 6 0x6ec0da81c12061044608881b3037a3f12088c1111f552cee59d8fd503663efa59dc1bb036a40ea3fcc4c7167502163fc8d1701090dde054837691ab453446a8d84983f4c5469990ec97f30ac48434bf7856240125dfc059008234aa5dccb41098e2cd25a4c5a307961922205c3c908152a6e1778a9a9267285415c893296872d0c5a4897b098e25b25a4c4c909aa2eca5a1c96b172e133c5d14acf8c1a10fc5674a559a0e343c3038cfc8be3322c2698cea8a9b2a5454082b5129d102e293854d0a411016196936d23010f46205929b080907162f8879309f60f440e291ca9497117c0824a4992621a9c6cd4a4189f603324e1c1cb09a645824dec6b32745063e22a81690de6025c6b58561031d26ce21f86769337294c2688a4093330d1c04d498180ba016c46b8925124e244c3068f2492c7482c9d48a4101ae2cd248ec015003a0164972490388b237ca479c8f31d6e036406b8b3291e7269449b80df12c522f63638b9491071b7c92e48619f760a72429d33d16b1031e06381248fbf438c8748f8b1e560f743ef484d82fa148a3d8c7b116d120de07480f9005117c629485f09063124c07042c78da60b1a115c21b045520be1df8d1a905b06d46e5481d8a4e4d6a408c42f1c591ffe2d48b4883cb16a40f241a389e6068a3fdc41b21591c9e1ed87268e6b13ec39a45e78e32179a2f9c7190be51fe620a886483cf1b4c0f344dd8b2e1372101c02d04051f4e369933287e3109c1f847d189c236ba3e3c6d7183d1e4e2948d528f1f192c45e40b780e202da3c1c4590f051b9631186e48d1b1ad434646338dde18ca3c6c6b526c5102627b84088f171bbc418461d8d6e18723bfc4c311051db600b881c829f14c40a747698a56503a3b3c04922e104ce0dd81328447471490282231771152613785488ecb14c4327844d21650fde38b83f68ebb0cb42688a548e9f14dc07a84fb1b511d3630f93348e8710f433b458f8b124d8430393192301082e2c4858f04151c8629e933e831b1c840c693548e6b03e41a684888e3f189c3ee471d8d6a35aa373d08910c6121a330c7190a66384a126c6250499197e19d84848cbb14040b1465b82d22d0a31fc53322b909fe068827e8c7b1b4c1b893288c5718943a946118d6a489a2fbc3710da6116425c45f38a663e622f8cdd507d6354a1c4c3891be517be10a82a48bdb1854216935e8bd30bbc39f45e78a5e46220cdc32d08a603640cd45e581be11e22f0cd071a1e195468645db847e07d411745d780e2014405491b68ad72fc491f87428abf1b4c25e45498846177c3ff454798020f24053454585de01fc88282648a870f0c63e8469020e012c02191ea8a37317c26a89b48a1b19ac32044bf8a6a12121c4c57b071215fa258c4bd017a20fa257c24f040d128613c82e505390fde1fb8c3a892b00fc0ad44938c9a4452248c0f3175d111607981628137192c04d44258de609ec42644218d6e134c06d84210d6e036c52544218d1635aa20fc2451a6d10768998851083a06b430f805f00ba10e4428818b0da6156c0bc82fc883b14b4299920e882f12b409143e785de0ba4552431580be0c521efc6b51b7d0f5e78583dd1e110f3e7ac9008807300b401b80391dc10ede00c8023020d0e7607e80eb16410e6e38c920287074f2c20a890286fb06b402181aa86f7091487643738e7e1a042d9436581864c921b1c10f1cc9063e174818e86bf41dc1ef8f70858f13bc16343138ad2204428842f982f2392492642f58c9a455a16cc02704a10b562688d3e85a7344c2da42a59ac6171a150c43f0ce10966277882e849b46f49ec8d6323a24eea115d17d0c4a4922114c5c70d520a92112c353252508462ca8617270d07c6385840e83d719fc33d8d6a83cf167c1b985f883ab0dc491d41cd8d8e2f020e4c52f0b090716012801b0209070e5768ad1087e2aba0bdc8f302f6135426b8c52837f017495641b9937a319a0c0c53f1cad05ee4798c9b11e6134c62e41739d7619bc75e416782ce3e5c09f8eb482cf04b409a8e9c82af14fc65a4147817e05fa09bc1371386269426289b2826f04dc373899a826f13444cc412f825e3f4409a8ed8825f050c0988eb882371adc16c411783c60c1a08ac1471dad033e1779374819b0d140e440cb8d361a746be40c985ce2c42062c56b02b502d61e188da814319340704087810e36cc04ec0bf27f1025e37886b5188d019e893813902924ad202ac8b90dbe42c2006c2ad05f1002e332866b0866191a003c3bd0c9a32ea000c0011e92019c003400980624f2a000c00700020e047a7400780023d3c7a28007012e3d440058f3d071a3d0c18592f304763cea003c0071e8a01547a4800d1e8e029c9618f3d00b63cd40048e8123aa1edc39d93d5019e07541368f4105fe3bd4933400d9e92001c9618f3d1e8a01540068f51013a4c1479f409d882a002474093d504ce1c72006c26f00123a049ea8376800f000402a8f45014a3d3c0048e81047608dc79d8f3d0062001c7a892310f1e46bc3db873125463ce49e58f4900f6109c7a68f47083a394c0068f34800f00247408031000e025c21c8f491e9a4eac67f4055813a01547a2409d9a4e019e0008f4f00ce18aa02ac00100163cf402a8f4900123a047a7823b1e7600c49f493cb1e9a1cc439b91af0eb249ec0eb817280cf10d47a6837b1e86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c02c80671bbe1c8402d805d002a00742b4807d020a0fd477a805900ce3b840b381c7117215dc261855d011622ac00080ad1112221c071823f0c0a0e44476803910ba217c396875f0ce61064220922b0fca3a640a58e97240a09bc113488980fe223a443c8a9056e230243cc5fd0da9203694a88788e4301f445a8569238e222a071d2c5002a007c110924f1dea1aec47f407d8ad2017c02e805b00fa369c15382a3047638a4071888b124623ec46989111dea044c48c82ff1afa4012071c07d054e08ec02e805f054638a41048db31b4e15a4358881501c60bfc3908d7d10f6233c46388c9177623b2071c5691dea038c4448877110a221c43e92cb0de64b02390c05917ee3c1c7d1813f10f5127e098885a88db04d40988eda80fb01f41fac56911190dde1378376866715a4444805d00b21814306823f0436221203ec07d1aa615a400e8015020e022c02d80590572224444d88c5119e0bbc26783f5022a12042368333120e072c1158d931a7e1834463433385720cca236c05b00b2045415c88c5099e226c17786b100be04d40988ed11a52127c8c984f3120d0fd603e82b9118a133c44d88910ad2007400a81070116017c02c81e3066604d42798f151d1a127c03f8f2b118215d4981433380be016c02c84f31ec201fc460834507e901f62b4888b1146225c47d88d3022615a400e8015020e11b4045805b00b21c840a18149101a225408a8f53090201fc10188930e661d5c03e8332912b15a402e805b05fe078c2799001055a3faa406c05f00b640544068fc89127016c6c8900d101b13cc0f1472180ba016c02c8ea9055a36bc17f81151d4a13cc0e5890686670c2c19945699d3e1c8449385690c0a08ec406889d113e224c44a489f9d3e1c8426188e7156622e2449c90510ae1ac444980fb1171224e00e801511260434348918f11b1227674f8721113920362b4823b1d3e1c844938605101a22766fc88b8901b241c268890510ae1fac42c880d01a2225615388b8901b134435888e91c0e227c2f488948e433adc71989270ad21814390823b113a2474719805f00b637e461d86911126230c355869f11b20bbc36384bd0de64f92390c907124e15a4302805f00b6134475f8e13101a071c39048e98cf61a0c39748e588a61c722b4c92700b601642b488e911ca1afc559816107f34b1402f8059074e0e945a683f916e923962b488e491d315a4472805d00b24ada2b4ce4f1d3e241c2778e150986017c02e8059047e086c2b480d111d217f432988eb10ae21743f5872d11ea381c73248eb898623ac48248f591f24c2c47a48eb9226183449248e98436082440a88e910ae34da474c81b0fd623a470388f911ea4b2c47b48158436245c48689171ca515a602e8059047e086c70a8df91d3e241c27784c3014a017c02d8021002a056c1518d53038e1aac7148bed102a15bc2b48e55087a24041d1851f0a560d6240ac21b041220544758859122e242498a890c922f182448b4ed98e3246ca486c21b12192396472805b00b23b6496c4ee18af2078a76cce33117123b615c91f3118923ae40988151036216436e84d111d323a447692cb11d53b5e9628ecf8c9a14c46ca4ebf8d8e1b0c30f88c89c9f3a7c7274eb985720adc43c488f91220adc4474eb789d62392719c4e51c664a32751c80325d5247602d84ef1c26076c48e49059aa61b72473c90511cd076602f805b24f1074e1c68dd4812b076404a81d29d3f14044724df980b601640ed8df89d370ae4467426580fe0992281c50311cb016c02c81e102c122064728881098e21fa6dac5291b693a0603b80731f693996476930b11d1220e44188b89caf1bc439f4e538c16242248cc60d0c0e2462340c6f11b8d16e637f86810b71393e36f805f00b622e42779255101939361a384dc9c930c9c30f83a49c6703ec4414e2d88a6388e9e08e629c2b13ec07d91249c27016c02c84ef02c137e6079815a9bbf138427988b889e30a0427848e589aa133c4724dd1820243dc2b84dcb826a3f22490c833124136fe27684ff1171143e02f805d00b6143c7fd4daf80ba016c02c8eeb05623ab26cdcd7d17ed364602d80591f8e3abc0988ece9b1b211442e4d7d80ba016c15782ad1fdd351e2978d4697ef017402d8bf7213935ee32a86709ab7131c9314d598b12181c2d94d57849e0b8a4ebc04b13ad29ee359930694034d9c53d82ef140135564f882ed14fd245636e885710361c0470589149aa71b1436388c49a6f480436e86c511ed34ce38881929a5f0b9c17489f29a5713ec559c0fb224a37e43558d2b1565064e0c98646892b387424a4ab38e6a4ce419d8ab29a570a0c6fc4d278c9e0d4429a92888dc718841a584f90dc61c243858dde9a3f0bb468f4ab58d361a7427c8d7c88fb1af4060847d0ecd26de4db8ac3098e2ad25feccd3048a2ff2691c07f0001347e2f280df10c1346e03a80732079345e35986b518e901c603a807100ee3df2689c4f319ff14bc2464cc3a1f6122a0bdc32d23b104de0bd8136997320dc244418f85d2063a64dc6f719352ace87d8ab299371ab4234c46919350b1e1638463262d326e2338028879f3d641e78f5d07c2406a63ed08520e6177c82c4c678de23e4262ec2e905ca281a629c6f31831311e87e8ce7196613146434c439ba23cba437c86f1d7e06d475141118222) (ReplayFast.packedGroup 6 0x7c72c88fc8043381400fc05f00b6016401080150ad2038c017808506b204b411d80ad003e130c08a83a710fe11343bf401f80ba4594056812d041200bc00a80e3004202141ac8569003a01540858039003e0744183870902ce01f42788251124e085c40a8e95122901f600a856901c6007402a810b025a08ec02d807d015a00bc02c81150716490c01c8d89120e02140528557025e158c4c041d1807200bc00a80e3004202141ac8539258a15a402a926f10d6193402e9165025a082400e810b124e085c40a89151225017601c802f002a038c010808506b214e42b4805524de4b14052805d10d61934334405d83a202b4096823b002a15a4071801d00aa042c052805f00ba016c02c807d022a19ac0c586d30a0d0746017801501c6008404283590ad2007402a810b0072113476b92d31fed059e2b48085110a244415c88c6815b04b411d80e30ad20154937808507f2130c017801500420d6401c8539258a23fc326801d02160bfc03e8209014a19a48b280ac825b00e4017801501c6008404283590a7215a400e8055021649bc96280a500be017402d8059187608fc19986ab0d3e0e4439084bd022a077c0ce88ff07e6148c2a98901205204d47954085802a15a4071801d00aa042c02e80590436189411f405580aa3bd41fa4055810a00bc0718039258a017c02e8021002a0bfc18280551b4e0a9c1518359041208ec714926107f201f432684c3015b249c15c88151b02231c38088ca80ab00e40ef890700b600bc052805900aa0d1c22780ad07e9015601c81df005e017402c8015003e088411f839100a90216017803900ba016400a801f0d7e1aec110808503be08fc45c83911b91021635f85691dea2034445402f87ea00bc02e805b00b20214096823b1dbe04d47eb412d87ea021443d803903be0c14017816704561afc962805f00b2005400f83a3074a4fec21e84c31062498412888270c9a237411382b9025a04d40e842278072077c48381c701c6228c68b825e810b0214017816704561afc0718039258a017c02d8059025a0ae415682a9114624444778d17044e08ec1d1824b1d5e3ab4196830111c61134418926111be1934490424b80b2017c017812d044e08ec1d1824b02ce08ac15c891112461afc01c92c500b604fc0a1830b05fe0c140ef90050a1e3fe47ca8e1b27f6181c01991bb07de3d5c96e8ffc861710f445180e302ce08ac68b88ef12221afc01c805b1b223f146c9832d0602238c2268831120e097e6b488de844f017402d8059044e3a9c17f81431f81092e02f805b00b2130c0a483a504763a9a096c0e311a6230c26a812c83b33aec0a18fd2825b00bc0b3822b11a6231c44d88cf025a22fc173932c825b233c46981670456231c30680e311861afc01c805b00b21a4411d8ebb201e050c1968fd311820c140ef8830810b00bc0b3822b0072016400f82b107ea04b409c8135010a234c46388cf0c1a11b475082ff033a46ec9648251056200bc0b3822b027204d404281d180b2234c463889b119e18347478efd04be4cb2042c05f00b2181411d861f1dc6232446988cf262a177c6c6402f82ce038c01c856900ba016400f8209047e30ec15386910c0a1aac34f825106661c8433383971102241c283848f03b214f40e881c705fe46ec0ce8085005e0ac44698ebf267d00be02f805b070600bc1858ffb1fea092c7d9402f80b63ffc017824b1f6d0e0e02d8ff91fe6092c7d8430b882a016c02c803d061621941c187c91d5a465c93d408580be017402d8877026a3fa47f28f551fbe02147f1487780be017402c8ef31d0a3bb47778ee9010b097404241d182ce082407186670ad22204283848f00ba016411f83970666007c34882511b22490c0e8805f00b621ec03188770286372a43dc05d00b621ec0a181351f85074602e8059041208fc30f8883007a221c18581d107063be2443c05f00b6016480c81351e35074601e830b082a21941c187c9232e0742441c0a50cd50746052805b00b207443358ebc83a30ac409881d11d95220610481670d2200e443ec2fd1b1121ee02e805b00b23aa40988ec890ef017c02d805923ce3ac2333c167041230ec355869f06661c8402e8059047e187c01c82a70d7e038c96280a500be016c1d084bd022a0bfc18281df034a067470d92970cce0fbc291855912023c5c85390d100c643ba390c0e30072017c02d8059098612f408a81df11cd0cce61d869f0d56017402c823f0c0a1a44071856900be016c445887710fa3afc17392ab098612f4440416787ea059c312823b0ad20ccc80b8eb9114e231c106889a8667016c02e80150ad2038c00e810b1dea0bfc11388d30576229a113cbf9173e3f620b3c0150ad2038c00e810b0072017402c801f047e08841fa8ef5060a077c98040e38072029429b80e31b6237446ef88b91baa156c2f940e3868a0d2c01c853700ba016400a801f01c6377c110823f071a220c38c915c81c7005404780390a6e029402d805902020a9c0d8916f04760bfc483844f00fa02b60b390970572401a03ec56911160ccc6cd887a807315a444692e7007215a402f805b00b2007400a807d020e138495f8e3b022a1a7c0f18575187608ec1d3407d80b601640338ef509ce078a01cc07d0e420fd4056803905762262056c7211d360fd201cc015003a15a403e810507ea)) (q (ReplayFast.packedGroup 6 0x2eee5e284d117390cc629b913906612e7e0808dd105462dd61a6833b07e52a9e8818aa695e72bcc17382e514dd2bce54282eb15e50cc6369837109c211642588330964305ec10c821316411116037844496e30d942584b4f8d560a1441f4b4d979a13445d2417b98760a9c07e83f280f30cb40378e2f07be05ec0e380d100f22ebc8bf4b2187e6007c151455fa41225a228cc6d306e222841298c910abe146425d4b1381f6496a538c2ef05d229c2444c06f0c0a1b4c22c8371223a1cd412c88a111112ace27d8dd494fb1bbc5f24a4381be0bb439f88a322aa4e7a51bc6ef14cd280e89d8e4083ab1b4c0ea49c1a7ba27da4d6c2eb05de27da4d5c6f30dde30324d1c6c50d8e2eb24cfc2b9138d0e262a5838893030aec4ba48df856e2e7246ec8dd11bd257615c895c92cf249c15b8956924f2c14492c2bb12f1125629b913901ea076c0d884950355248e15b8b6c9243330429f8ca4883f05a420f491d90fe0a8a48dca9305ce2e02455c691054e22ac48cc6f30dde304248bc4eb0ad123f66aa88fd05de281248ac0df0001244e34184709223398c1ef845301be2be22a9c2ed0aa52436293884c92130bbc85a48278d7e1be414086911b66084c10c80e70ac6209a483c1df01c10d061a0914e920b03040834045808a01240d84903854a01b411f4901869614bc27988f88453086c11448f98c0a205447c848491fb0a2c1758d5491f713cc966881511f3117447bc45f119123d6279856891e31814477c64f1a4e03b412648ed869601bc27d88290b3211748a448eb887e19d2473c453098e0a447318587261d0a46358829091c70e8c16493410116101a46fca7d05ce0bbc58980e11405237617582e505da2a7c07089ec91b31bbc68048d78dde342a469ceab18d2135c4d148cf96462da41d68b4691970bac1728d5501c22a8a464c21d042a00a2463c64b24f922fe15488be918b07842bfc57f00f61612461c1e102c520562e385cb0d4e2052114c6050b8e08a42cc859b10fd224e44985c69183139c38d48bf8ada467a278c8ff0b010d5e00b835709e217be30291830d76170c35386a10d3617ba330c34b09f6198245ccc6d0996317a45aca43146d198630291830b861a9c2cd866089e318142e585c506ae13c2455c0d107bd22a61a88ddb12611da63b4855890f721ec4d58c54914f229c62b84cf133d229e26a84c71359228e17680df0e3921de27d8dbb10ee375244fcb7102b5227615d89d4839313dc0f081c89137116c2948899909a02fc291489794ba2b7403f8c3e912b26ec15d90a080830d341d480410919224e11983a2832b0d6c0ca48918a3a1c3c356426384c63192447d21f074522360a983a290ff040c43f488b86a6121c242833f0ad90d4e29a845d055215b41a9848c8bdf17bc245451b8a36131c26789a691130cec01448878c123412442c8851932133c4e0488589ae132c4d8488389ce181416b80a711030db49d8487f81de00a2308c4530c2121ee26784c7133921de19d856c90eb14042b4486180de03d427d8db6907b1be402e80e0906f03b4014482b8dde33da2a9c45301be2184239439d9b660a0461d821304321afc37c8365104e154c1ce859d01de039c406482786ca4f5a40ac711090920361408c3b0432451c6d980bf020d202621f91dc8713116429783888eff0c9c26fc4df12050e2689184df071119f6080867d257515a60ef85690be51d9e33180a68e43198c914842f19751ba63598e748dcb05a491c41358162345200ec3cf026a00744b383db07c23a2236fcf2d026a40aa33ec10121ed11f69c2823e802b005423e4669802a330a333c015193511a600a84688cc3005465c42c7802a0b1a2f7c0150ecd15b600a88368a8f00542a34569802a1982152c015054905c600a817086cb00541b24563802a2c822a9c01519390e7600a839c8a1f00548e44503802a388227fc01521b913c600a8d62894b005497b4415802a4842204c0152671093600a824c87f3005489b43f7802a30021fac015221d0fce00a8e7e87df00548af432b802a0caa1ebc01526a10e0e00a8d7886eb00548e84333802a1022185c01510550be600a913280f7005403d40a7802a029a16bc015220100a600a80288553005487d427b88a6131c9a9425f89261ffa125c1c72729089e362845304f6388c5a741d18c1a0cb40e88166842f0cb43ae81d18cfa19fc8ba85b282cf4edc970412d89aa1842071c539107902e617382d6815b1e3414e40a5a5fe1292042c08505ba4dc2042c64d078602d4322859d10a101f66c288750d4e14ac1e180b50172148202fc01508d24c74014405d8d5a016e00a837480b3039c02ac015101100e600a85ee805f1bc48884021867e12fa00fc01501fa3d7a00ec3d71d0d005600f80150042007427f83f6803b007400f4021803e1c5c01086df1b7e458a010c01f002a1c5c61d869f2315005600a801f0e2e36f447e4015803e495c00a84f9003d005600f8015003b36fc92b4015891e00bc00f87170d72007400a80210ada00e48d1888d1dea041c48082fd0a5a20c417c4039805e235c4468113003e186c052891b0c4e1b94492866b12260bfc3038d7d1fc1008600f84ff004100be00f85031cb222e400f8505003e140c48382090dda1ba48928ab30c0a034401c802f11e2246c4898e0f1c0d00e6310801e805f) (q (ReplayFast.packedGroup 6 0x4ec4ab429780822c140e28b3112ae181499a8b3d098e201a0cbc8f90c16203a020cd53008104ee2808db880830104197860d0c16065c00989011b3d0106197860d0c0a065c00984f3038a14bc0208297268a13cc35e928f0b2a45ec065813a865f0adc4928297832e004c27981c50a5e36e20cbc297032e182c46f860b0576249c3058013038a18146fd93e10c160c9c2f780df0dde1b6c1ef4297852e408c1558093065e4f7c08482bb16ae0adc2af8000865f01bc0098501052e0aac194c1e1118602f408642ab843a084214bc1970c1a1e7c0cb8605038a4cd43068a1484fb1c640f0814e84871fe462d84d51361065e0e286050db633520caca7113c60b9c4fc4013802607140ca81970696181452f93468027004c0ca86050696071436b8a5f26f1004e0ca80130c1a07143028243068a297c3cf42438db60654009860d038a4b6c15d8091056e2f0c5478b8b12e601fc21f84fb1f0d0656009860b032a2d8c00981950c1a090c8118b5c8487004c0ca819714122d545418b27087e15620cbc297002506566a980130c1607143028195032e0adc5ce8a1717762f6415d80df0dde25d448883df00de13bc19383a8832f0adc0e28605032e07b499a81f39822134426b896a83db07b445c8b9883db13442658b96832f07143028197064e07b450789c114324cd43779321142107b60cb8327038a181415d81f3266a07b20f9c96b19b625da0f6c013032a182c3028ba8832f0654009860b038a18140fa820914fa07b40cb89c083db0aec3588a4312d6065e99a8ba8832b004c46c80130c1a071430282b717a21bbc3cf93351145004e0e285db00260d2c0ca8b050c0a2f920cac5db119e004e2ed81c50c0a17945828013068e408c3278753043a238c4ab40138bca2d442ed88fd16d22c8c5828b3109a21bbc50281c50d6218140f9873f0e8e1d2c37f87f70fda1dc415c896100de004c5af8195167a13bc45893b10752071c9ae8327271e11c4948853d14fe11445a3852500fe05940cb41958d621bbc39f87ed08a6356c8d28327055606541d14013960a1b1c5b486ef115e22cc2d486b10c0a173499a860f14fe2cf43c484531ab6381c193832f0652034c0fa8013041207b413e82430b261ca22f2c5e519ba34de15b8ce5979213445d04cdd838a181466ac2b719aa337415d83271aea25e266ecba114362f8466dc0df0dde0f7a66acba114362f845d880df0dde23925f2c2b921f235bc4b045db8bb62db25edccd50c12337252fc4fb1add176e2f282b710a6176c3588be10dde1cfc3e781c50c0a0aec4bc84fb1ade0c9c720820d1525201e58286c716d21bbc35886050e921cfc3fb87ed0572258499a806f167a38b42298d5b05560c9c253835b0745176e5b688530db6201c2ed85e585da4b5a2edc6b10e7e0adc3f68ba11436176c2d885e4924f0adc4ba48f994be182452c48a98c9e22a246cc60d0c16367a467c34b056e249c27d86610e2223e23b1c4d119b517be15b8bd88ab316545b486ef0d6218148ee83270b8e08242a2435797a618245ed41c59a6e07141a38605229e166422687530c9e111c3b188670a6a349c2f7835701164c442ac86ea8ec734dc0e286050ea6082422690230ec6182c46c8b63056e285c3588b9d1776290a3b1c20911ae2db496b82b70bb71ac45e48ba109a2290a0e2cd370bb607144678b370c1642ec35886050e8e200c5f282b716d233943b1890121411d8e5938b410ec62d2a5f2c60b0c0a2f945d58bde97cb24045f28bb5179a2e548a88bc0919f34dc2ed81c5217610f435888fd132229fc5918a05119e3dfa0e2c34b08b614a40e292cd25be211a2edc2d70bb5354e176937a99cb2eac5b14c958a0239aa5d5d21b0f79176e2ed8b37913a26b654182ef1411227617682eb13e9176e2ed921b1992182c69b8605056e4b3c44e87bd16c522764238b35113e2274504489f89a2131c59b489d8d621d2c3d787ab087a2a0c5aa8b2716824d1c5b188011c5e477499392fb2142071c19383ab01a2227c8d48e1d0e2214822edcb090bb60bb44d689e48bb7486c664860b1a6e18145d487bd173a2eec50b8a7d0d621d2c3d7860b0c0a290c2f28209064e07d42e3889d0b3601bc2ed4ba994fa2e9450f86b10e961ebc06f891125f613445d449118d621d2c3d7891101be290c19392fb041207d45d64a15992a0adc451cb9b142a33944518baa9a6f0a5c6644d298c1a1e7a522ca3925f6291268ac6d31a29228e22988a2852f183414b4d1586e2181412c88a106720d24014811d058d342e301847099cb2e6c2638baa9987326c2688bc899731b143638baa900f1bbc4034c9d8d8a1b1c5d840bd82c602f40b041c58a521e4c21381c499372e843068b9a992b235c306882a992343f4306826298d30d142074c658552197c0828029067619a232fc4fb090e13ec32f856c98bf439497d8c929173131c5d44541917213442a04c55874e0ea41b58358916313bc1d4816102c60d3c08e810c8d8719fc36386c3116231545c64263992a098a62bc6c7272d31569df8bce982325c426a8b9891c735bc03784ef11c50fee27783fa87d74d741f583a4981b0bbc56a4c01856e2d725fccbd70c122f7a54fc2b7268d257615b895c944b0b249a549ed944a27b41748a9e944b0bbc1738a2497ef1bbc58f84d119c92fb663f84d119c1) (ReplayFast.packedGroup 6 0xc9447883d3078a113c58143d38b2a087c1e98893086617f2114c22906790ca61b886d311420ca219ec01300760a963068bd68027004c19e82a510c20102152c0131a560cf20e2c60b0c1a267a062c1db0189004e0e280130076079e3068c00838b0a940e2833d0496079a1aac59f06d60ce423383fc867b00ec306801306a90ca65a78c3b054608645b8430f8e32180c0ef8b21089a47dc1b5833925a64e92152c1c5002600ec19e82758c1a0d52105c60b0c1a0ae44e3827d0c05071601d801300f3182c3068cf0802701e40e2820b00261d3c54f41c5838a1bbc1ba8da2838b1b6c30281c504160adc54f829104ea2cd2148d335082a1ef213ac079038a082c00980e1056e1ac45b48a9f16aa08ce037874b0f5e0aac81181db044e03440728d6b1c0e09343458b0d14ee1c249168832844f076c047917e84170ca40e241dd81c226aa0e2c03b0c160dd415b8b6281bb01bc2778baf01a24bd419383a50fce0ea206ac4fb01f61c446d4407986ea010403c80d52046037428081dd00de1974072824d25de47c2073c98d099e306a06ec37500822404022807881ab1814119407986ea010443a83750076182c4ae403b98621fdc03c8be10dde00ec5e9858b01aa004c582886117a61ac45d08cc30e961d1437f87af0f2e1e8c36c9323052211bc2d8939e81ab01e401d8bd306ae2f8437787f71862181406a8dff16421a7c354871d06d639c42fc40d580f200ec618835717c21bbc3fb8bc90d62286c0738b1322d222243a38bbd17023a8c5d8403b8fee01e45f08c310c0a0b1c009874f19ca1d3c5d08605058e2c142d486ef119a2344358874b0dfe1ebc3d186d903b603742388473052200ec06a830f0b2616340e240dd8e9e2e841638b0500de1a2c2298bb109de2ebc05e80d101e20f7c14e832704120a9203cc20b00f2034e3778da280f3034c618886118621fdc06980dd04161c9430286b110a61b6c15b8b511662089c59e8d15266a2c8c21e8078844f1ac411380e1162d082e06e80d30fee30c40798db31232082c125cdff050a03cc03781db0496031a105cdff04ea2e7c36386b117b631ec26881db092217bc2298e2319f503761ba892281a71fdc6188041100e034c69580e681a701046188d2b0fee201c5ed8c7b008230c430280f711ae034c2f780dd0416029a204c4ef00de35bc9d883fb062a0a5e204802300a9082e27784471101037627786b10e961ebc268806f0ff210f471781c7089e058c21480d104b20c9c97a40d3900e065c3fb8bdb0082235c35887470f221c0c26886c708a61a241ec82971ad6398c18780dd01a616ac485820b19d91a26229804111ae1fdc4038bdb09a21b1c36b86b118720a5c9df868919e6469467648078c0a0b1c02042978d620a5a400c0fb22451fe60378d6f07f60d623fbc7f7110630c232ec06f03ba19723fbc77118611e264438cfa8ee314043b7c1e10e5301bc9634725856e144a33ec4f30cf91c765f080e1152609145c0429788a60a5c39f4703923e34d448746038a66077c5908025003619440478d9522f206b2119c7bd243608ca1bac605058f086c61d822b8d520a0c14283751bd508466d3917d045603f416340458a66408c0ef80450422023c60781ad017e042a022ce35008a023a114c34b04510ede6d3917d04560edc14283748bef04849b5845f2575119622c84e108c917be6508609194d179629784f30e321afc90186910ca2084c10c82a922ed176e1ab8591857215664e889ca88cb1b4c1b884b1169e0a8a1bfc4e10bed0cf6280806f065e01bc280860516ce1b4c1b893351a2a054c22586150ac645cc989804b0aea2df202cc0591b650cbe0f092c683cf01040f383298b2a18141558deb22fa0b1e19e83f283cf010430281e704f70dc468a825902a6092e30293350da60dc445080f7058e158c90d929c83cf0104073860d192209ec6388cd3193e20ac07b806f0d621cfc194824b03cd09ee0738c910c1a31dc3068cd90d621bbc39f804101ee01bc306832f087a32940f3c7ed0c0a09ec93183f3064e079a197c6b10dde1cfc020860d1c5e071c65283298fda01bc13d8e0701a2031e063815a81cf010435880e714a2286c52c8a3d14c61344363858b0dde1cfc1948a311a2a291c229829784f609d488640e78c0a039c99a90fd1912010446b8605266a3274358873f065e17343029335193a0a5c65a41e786d60e8a073cc890082181407383711a2a096407b83592436079a073c04121fa235c64e86b10e7e039c197ccf3195a38b413a827a81cf03dc64e843d0b9a1ac414b8c991942200471783290a7a071c6148447065e0344073871d08a2180c295851d077e0fcc02a432f80de181415181630d3e1aa41bf861481ef086407b4329865a1dbc10488aa852f1ac439f87ed08a609ec97d827501a603748868e230b261644487890b038b183c3bd87248083010414b81c50652182ca05432980822c720e2c041052e004c2898901038a18146fd834f06510a5e0098297008224041558329268d08ce2ca86bb0c0a230427386d306e2075457588a104660dd497184650e06312c35643298a0201bc1944297852e23f43068a00852f01045b486ef0026071430282970c1a2bfc1978b2d0a5e04ec4ad432f8d621cfc3f6879f1bf64cd41938d5b16710a5e0208013038a2c145ac82970a5e)))) (q (q (ReplayFast.packedGroup 6 0x2e7c28c45a1809621a22c9c59305d22a6a2c9ca2105ce27a22c8c6c50d8e2a241778a1082434dac8da81208a3301041e984c688bf117c17782e7144d131e28c82ef05ce131a28cc519150a0ba44f245198a320ba415c893e8a330ae4494445f95420ba44f743d385021a448be845f07a6038222fc04105021a441ce820922fa004c9a486dd10ae206c28c845f05de24ca28cc0132242146450c82ef152114664a582ef14cd081e36b861f040d07d630c81f488cb162c23244c794160ae449744918fd631649db90e5184e0d54646446588a64a6431a44638c9e171222fc94905722a3a0b3c013145e059c51d4447864a1a742ff43fd9016012c1ac43b78da60dc422c84e1107d010602083578c320b1a155c0452599081e07084c30a3204da062c06f0189010610380f70466009402082ab06ae0784092912f11ae15f400993e48557081c695804100260aac64e90fd11ae34fa155c8271232004c2be8c8905aa33a2103c041040e0aac1db43d384760c3a1dbc2430afa235c0098d3e8557081c020857d11ae004c15588d31a7d081e020857d11ae004c23282071a7e1794442420788ca087c020857d11ae004c69f84c3110a081c6f943758ad220321abc82706530bf476c424b90fe0cac1534225850621fc11283f2845342fc15e90a88083010430f801304520c3c59080e118260d3c9a483292692304c00986d7049634fa1a7c36b0b3e009430f86d3069e4d7c231861508724be214bc371069d08a60208297101a0e7434882092692004c19482290dde2c7c2638cb0852f004c609829701ee08cc2cf836b069e4d24194434f8c3e1b4c2f69334869b10b430a432981ee08cc1b5861f00de1ac43a48d3f1082130c3a183a6852f010414b42ab89ce0a42152c5870d5250142da42979826004c09684c30a360a4630f8328825b34fc33f86c712fa2e940968a1e8497187c2618329026d08ce1f9829680832e7c695846500820a043488db30412084c8a3934910fe051c19d8dd5098608a6009932d105634fa020c21f1a561194009804122ee130c6098227a69234fa020c21f1a56119430f801318264d2469f84c3044e30ec151821310fe0cec020422796ea0a0c0208488843f1aac22f845d00a9081e1a6833b07e601142d08213045a09541034045869a0cec43f82a91d25010607781031baa21fc154856306d60c9401dc21f073d004e01d83750082011443a804500760dd402081db00de004c30280e103ba182c46e902305560a4411380e5049a0846384820b85fa0c1a022c60500760dd402082111202011438c820b0a66077c11488190466171c2cd824a8467077c2998232849708bc4818233843a023c71a42298e3220641a79153011e45ba105c7191032005c0478228808b00ec1ba8041041608441ba80448453077c299916f017e06b2108c03b06ea004c02080e1153e2bca105c03b06ea24041e941e784220eda01dc20b03ce0d5c01d80130466065c2b485010b21079e105803b002618140f3804110ea00ec30280130416259c0f3c30f03ce0352105c3fd007621d4694803b07fa182c306822904162f3a114c3fd0076181418741e78bca0e743b8880c807700ec5f482a50077004c01d81e70452092c0ee806f01e6363c10c81db092209ee0628539044d092e009819704670bbc119860915b108a60f380130452300c07080130c161834606819683cf00ec0f3844704f6092c49141dd81c2077213dc041002634ac13d8c9101aa0a043488db300b208248a380d1028e0d542388593115a298c1778ae68b2728c41778aac88e328f41778aba888f079c42981e70076004c2238c07050211c46ff8a5888e30bbc56c444785ce2b620f3c1e70076092c1fec60d00260ff41778a5c87fb183456e433d867a288c1778a9c867b0b9c17489ea84f734ac302827a84eb2adc1778a3884670bbc57042298c1618341738ad483bb232c0bbcb1705ce29fa01dc03b01c205dc306801305722534173898882ef004c15c810b92920b9c4c240dda5a64be206ac0d514520b9c4f840d585d20bbc551403b802609d415c893505de2532009c605067a042c0098501058e15a4020401381aa042c302803b0c160cf400986b107fa01040bb8b9d178a2c040ee806f0e7e1fb406e89a3175a239c703871101a2031206ec10b0076182c009817700de0ff4020833d09de03745c6864f049a03946db40dd802600ec3058177178a03545ce86b10c0a0ff402081dd0e7e1fb45dd810b2836071c06e417787fa010400980e108de03540098605067a0ff4020810b052207b4070806f0556408c358873f0fda2e940bb8bc70f62381c068822682ef1ac439f915500de0aac811860502ee089c06883df1ad60c9c345934f03e905de1198afc81ab042c19e874f0cc20354020410b8076182c00983fd088e0ff4020810b067a2404022410b8076182c00983fd088e0ff4009810b0dde488a085c03b0d62004c11483fd067a408c23881f30b56466c29e941b038e01041558593112a05dc085808f2465164e1fe833d0026408c2c985ab95ea0aec4b445938c0a0cf43de86530d62004c01d874910820ff4475847192e20aec57e43fd86ea0cf2114c0130076182c11483fd088d11be37986ef16fd111e4c08b0087fb0cf411483d3869618140fa8041055614dc10a866901da23241b585950552) (ReplayFast.packedGroup 6 0xdac1d19287064a486c0c7c42d0782113a081c04d09321a4461d822b050a1aa434f86ab054e03441db837105221684178935f09860e8c32980dd0cc610f4227854317f6040c0c789df0cea21043a4833d0c1a0f9a0c7cbfb05e2063c1f38749108219d4687418f97f6063c33a860d10820cf43a4418f85722e045e48bbd1742063c50d410382062fec17889510d1604b417782e7125d040e5fd82f10d1604b406a867310821294081468b87ce371c68744a5825a0ae417782e71415040e3f582b90949013615391870d2230ec115861f046e0134090868b0206141c08a81370a0e25f417e846c8d1730ec153886916ea0fcc11591870c3e013409086910506094435486ab0d16082a0dccbfb0372221e38180d508be4d344f6484d908249a467e47f78e060bbc1738a2c8d1708dc30f86050e121c2c1808643001612142618385064a0eac1c083e70bc21a2c318c63119f91a2e6578be31fe227620dcc1b90fed0e0660986b11afe1c0c42b885d0d16117a0dccc1311061c0c6878d0d0bc218cc67e404d8c0a1a4461d828304a20a14354869f0d560a9c06888810036040c02683810372206418341b98e121c2c321840f03710e0634f839707022d3a0dcc1b9110e21349ae90df25f106e660982f11286220c3a2872d111219cc2f081f303720ae432a89da911333a44698c8909a62772443c2f1110a164c06a833d07ce07444418ab0910b304c09687450e96178439687af0ce632248728cca9107035419e845f0f1627b2440cc3b054e1114270886890ff4094852907d1f120ac4098855e90e7193432148538b461942351c99d003a3072345c72d0d15142e351850a87cf34bc1f38a2a9093360436fc6df1a7d20fe36382d490670bf48d1482781aa34fa361c6b10d8635fa0a8c1510981126661d823f050608ba0a8c15109710f5617e81e323450f360d981b5079a464424c428d851a00941ea43e19d5e3ad41f08e82893f3cb481590811f1a127c82348198d220bf2407c0f31b6d201e87190ef0c5e42f236fc45f0e020cf20a4c6df029204e475d47f99ef63d84158897c879f0f140534245879e28cc5f78aaf185e09140b48fac8fef253c5658a95154a2b4456386e513e51ef636f82288f630fcc48e440d8a6a10323c2c23d046a38a23a1c3c1046517562ea8eef0ba63be239ec3c7014d1c969338873015e3dca38ed0290562429a321c00b0c8519ae38e866b0016168c89f471d80b6190a382c04b1209099e83690411f02216c78641199dee3bf476d8e8f1d76310c13380ab056204622eac5d524e10fb61f6936488db11b415882ad200111b6706909883b311b40ec47038f8e34fa36cd4011a7d1b0e42b87eb10b211e42c9873e8d171bbc3a489ed01aa195433946678d7e0a043334229a05642a415882288d13167c92085fc897f0a8c0af828502490cfe3b582c2844b2a6455589e7155245844a040c7818e0a8a077c2b105790136025804d054d00d676d80351d1d015629a821f097e121c19f80ef044a015233cc6551955055e0ab8ce88cc3278467581cb14d9099617782648cbb091455e465b85e228fc63a8bf3174631842c586cd114a456a0abc157199918fe42486768c6b30ec1518049225516862d082a68c13181c202c589080917b637785ec8c0718941a588fa8bdf44641a885350c9e308c8f293108bdb07ac69f45e58d8a132c69f45998a962e9c23085988b671b0c69f45b1a75a2e6a13ac85710b2206c13a45ab90361fac2d9868708ed16669ae931e88d7227c59484cb16550d4e3278351126211ac1a9429b8dde162c2d9829b0e7916461a88db48ad71bbc8454147828e0b8a28cc95309a2256226cc6870e5d131e29792de894b2a1c8728a8a82cf059c52b44918c9e4b8a222c69f169e0da41f942258d560892163c625058d08ae312822a80b30a0402c43d38d6e4ac210bc4d1042d0e0e187838286eb185c3de41d58c2e07521b9c7190c7d072638c81c886af1bd4767434f8c422ad21a0c70522250c3e2cc834085e31ac468b42cd8de6196a165c6ef1ab909d63598372841f1be425241eb8cf207aa103c0bb0ad50036136800c8103229c26c40418d6e4e6201bc03701ee08cc0f38081098600dc02081db0889010604084c3008200dc695806f065e26dc17781e9916a13442658a34810300dc07b82330102079e2cf8296810300dc07b806f0102042e079827a810300dc07b804104660dac1ab806f0c3e34ac00985910dba21743968081067a117c06a9109064e1d0c1d1408180261b7442b87eb004e0a043488db304a60824068814701020d54380849102ce4bec1778ab8810309d452292fb05de2b1201bc03709860a4401b84c300821b5c04084c70ad22e7c09b4081806e130c1408691228e02041ba820681031a446d980bf0656130c08081470676375201bc51916420d3c28c85ab03ce0204590836b0c3e0f4c01382570b3e010400986d70242141c2d885e5217e00dc085825b211e1c0411886c10bfd042e2c586fb0d62042c544893d150a1b1422991f3059649b2085c6b10d8e0ae436e894510ae119442a40818c3e0c3a01bd0bf205600dc10d810b05722a3c1738b7a806f061c14582a7211e096c0f4820f0f0a0bc4166904716ee06848408f8d026206d401b80808bcb1f541738b73057225fa2d8d3f705ce261c15c8b7e8b57)) (q (ReplayFast.packedGroup 6 0x30c10982190f6208ec11c821b02f6141c38b81c503c6155418382fd00f62034042888c838b00ec109821902061ec40bd8507065602fc061821b0eda4794118823b0472071440692c905fe029c10783c90a49083e30d820f04df08a4097c24b025e273c30389d48497092c1378607124109be662853f1955092e670860719b108a60ab812f13bd083e107841503b226ec81690ab21e6412486d826f0bbe212a107c3a3243e07641ec89bb205a3cbc8248f8f03de420a0e2c03b0426086408187b102f60f54283417b898600ec081832b017e030c10d876d042608643d88231047608e4068820909da05ec0e2869b0956083c193838b243e37c4114880d2592193417f80a7077a1904329825b15e2092c52a82cf908607644e6425b849235fc42b81d9103616ec4e742298412062a107c03b047608c410d810306561db4061817b042608643d880bf23ca08e41d1843d0452083c96482ff07de096c52a81d904ce27344ca832d1349096e1248d7f10ba1cb433b81d91326099a107c43d05e2390c5fd820f07ce096c52a8dc684b729a46438ccb182a27744e18ce6845302fc375920d1be20fb41e4844e841f10f45fd81b90026190c3269117089e10b432441c5807608ec118821b02060cac3b680c302f6084c10c87b109da0bc426180bf04720a7c06882090d7e130416781c505c6083c120858700f60e8c193822915e2096c184c2ef14d9096e13087950f321f3c2dc8cfc849729a46438909199508a6114824980f2176a114cd7f10ae206c3f585b7042311e463b41c590a208e472181710a1624142d382110c8906e66c08d7f1a7e21746e080d483172fec0c58a55031e0f7c63d81c51935063e0cb80d505d2300a0c5c6c307ce0f7c89e8c7482f71b4c2fe84c10872062a081c03b047608e414f82190d7e0094083821f0676040c92b83a506d2063a081c03b04320094083833b043e08c411d8239053e1afc27c84e10242063c1d180fd0daa05ec0818c4500b60c920bdc03b0432009408384e109f208ec118821f06761afc14f8239031e0e8c07e86d5024211fc261821b02f61be469e86ad10d60fbc429418f86d60b2418f86d50a161ab20bdc025020e0cec118823b04720e8c07e86d502060c942d1921b113608ec10482bf0aaa05ec2f0805521e505ee5fd884882070c2419184270d5a485c24e82490952152431640fd804a158c2fe8689031e111a02acceb199e14fc65b404d94ba2b7461f932719b100ee01d8b9f1876013435f82a70d4a1a7c3548283177e05ec3488251046a08f4184919904561aac068828b00aa199408181210a0e04dc07e852d057e42a4878902b211e08a4979813121b24204164838681fb0afc09b85070cca304c87890bf211e1784381825b01f9040e02a8c3b009a1afc15386a50d3e1aa41418bbf046a08f403686ab06d211141c98325049611f202ac03b173e30ec02686bf054e1a9434f86a905062efc0bd869104a208d411e806d233208ac35586290c861c24388864d00aa0484283813702060bf4183846d03720e1e5bb8522837304dc2838e2503722fe452a41b9a15242fc815904702d64322081c2c9062e0f1c227839e80ab1aa43558369088a1cf41c9832480770134036888118760a9c4348b750d7e1a9434f86a905062efc0bd869104a208d411e86ab0206121402a8dd50e22190c01d832506ce11f201dc2c90075040e61d869f23320134036888102420a9c4348b75237e1afc35286a905062efc0bd8691046a08f4030822b0d5603442618399070e0c9408181b9057f004c52a425d8c6234320dccc3b009a1afc15386a50d3e1aa41418bbf02f61a44068822b2332018411e8235237e01b4440886916ea048426183990d560e1c19281030cca0eac23f828b037220bc328886b070217848579093057e433a081c3ab07960f040818a5504ba0f86305860d0523271c15c8bce84bb065c3588bfb01aa055c2ac940d17b5040e5fd825d038e0f841f38291109a19dc0818fb887c32fec6bf87f710be25443af93af029509765fd825d10fe0a447dc866102050a465348cb313ba2f9c60a8ce70dca332a12ecd7f0fee1c0c42e80d50e5a19dc558843f15a505ee1b5878481fb1f1c3ea872f08a622dc560404d809a05ec07e818186ce029a07ec04d173e30ec1488121054e0a14348828302f603f40c0849904561afc12e43b7862e143c1d0425d8d3e466409b850704a2060411786a90d4a1aac06883e1076e0c9419c838d23c2194412e900b0229097612e852d10d60fd212ec55513761f7c3fc90bd04ba42321dbc317076d0fd6236897c87c3181411782510d521aac321864d076e0fd4324865310a20bf4647846d17f60f845c98be717ba2e8c3048bd487c335fc2d9885d108a246a1dbc6a90d560e84287832485230a9c61d8285009a2e7c0bd80fd0302126434f86a90d560da42228391064a1cf4053824b87720f1414641818d3e4664355861f06d64a1c0c08507074a0e9c19c842d089d06063b380dc809b30ec34f919903c60132081ccb719d60604667403d9afe1c0c3fb885710ba035419e89ed10361cb470592530cee19cc01e84190cae4ebc55887d707c10136026823f09321a4461d828304a21aa408181210496141c2d08115074a0ea41b785f5089e38ac01b89e08497126461d8283050a1aa4355824b16ea) (q (ReplayFast.packedGroup 6 0x9440218705045646640688719060e2ddc2b985790aee346428f80b709e2029c08b838506de126208bc03b014e0e8c302861f022e199421d83ab02d20bc41f3888482d32fec4434117874618145fd8719060e071c0908357022e10ec1d5803d026f333c6288cfd191629b460c81692791045e5fd8637022e007401e89e0822f08946288bfb0fed03be5fd803c81bb30ec34f86ab09ce0a44258407189ce111201dc0711b660bf403880dd02420a8c34f9199007608641f98db304360a2c0778b9f027e060428382311c860612077c07101ba0484151869f233200ec10c83f30d5636cc10d82130516094408b813f045e08ec11c818500ce0c541b383a90912113c09b882f01dd061611d8239074a019c19d813708da481c3de413f86d608c420c411780e20374151869f23321aac2838b7509161c2c08b40dd80e236cc17e803b0426086c10c8071054636cc1f98285088a037434f86a90d560a2c1f6818507da095c8cc84e1098608bc12482bf047208ec33282290bc2433c7d490c5215e3ccc156813f057908a66bf885d0e5a215c40d8d8118260da4104823b04720fc499785391a7e08a41468673228a0c9c2dd826e87e30da40478339228a0fc41d141858d5209441db86430e2250742a3818487db0da41f640dd8d3e1aa4355840505fa46641b483f501ba004c4e98a54880b1a7c35486ab05fa101220cc6a90d3e4852202d19909c20bc4261836904120fd460980dd13a6101468785e1108a0712202cc1310910fd61b483ed04a2190c384811687db187c11885fe87ab34346288c8b115a33f208ccb4910a2017a081c7c70dba215c3f5881b0206317c08c8c7684df0b3c13743cf80aa178487743b78782236a1cfc5e100aa3e6c861439997f6209c1c3c6dd10ae206c69f833d259627b2195cbfb0dbd0c8e7c78f2f2106216c82441a5834a339a18dc4e106760da41d2430b89aa2712182c5a30c910b3e32a8cf084df30141738ad684b7206c009870118824edc6424229802633a46448cfb0eba1c0462441a598d630d466b860919bd0676998851e82f70fbc8f2840682d70dbc1cf412f8de2033a08fc5f113c1046696585b509b231fa08ac81b020734147058cfa809b35fc42b87eb0f9a206c081804d0b6a4b2c343847318fd040e6bf88570fd62bbc08185b31cba1bc465f410385de11c48728a4c81d744f467e407180760a7c109821b0432082435f8239047608c40818b9f01d60c2c08a86f901c2016c08f80a7025e0d9c0f7807124ae0e941d38503082a21e2038c03b0432023c1b380e1078e104437c8b9f047608e414f821b0d7e141c36b861b239a1a749e28325226a0e2c21d8071023218e4805826e82330b8c0ce826e80e300ec07086f9030e08c411d8239053e1afc14580710c72402c0ec82c313761e9c8168f2f21061de4416407185c601c40ce81d902320b0c4dd876b0e4904be07080a7078e03ac08f805b0df21afc1b483650fa61ab4192812f074e01ec25d412f864e4994075811f0df2034435f84c309560e2c21d865302d618e4805822902f635fc097417b90ae217440d87eb0e5a05ea0b5c2e3033a096c52a812f859e07644ee41158076040c1858b9f046208ec11c821b0d7e0a2c721812f024205ac92b81370a9e1ef40d2811505fa11b44bd89790c1a25ca0d2c1a511fe029c1b381ef074a0e9c1db86510636105432440ef8aaa26ec81490bd01de429a0b5c12f0076040c1858b9f0476141c8e6869d02d614b441980a716ee0f14291416b807608ec0818b9f025e141c8e6821b0c360484118913502d60bf4182824b1fda2f7c3038bd6860b055c7f68be882d700ec11d8103173e04bc28391cd226a1a6c34c869d0e2e130c0908e43061603ac118823901a2086c10486bf05fa029c70d836702d6099e0f7865082d718a417e80a7030a0f1c1928649064e194c0b581570ce6210c42087eb042105ae865902d215641240b590c0825f00ec081830b01d608ec11c8369049204bc1d283a70672113c2158da484930f3c1fb412f8076086c0818231061608ec3e99265025e08a61248a54825f130c01d823102060c2c11d87d30432084c1b2836924ca390c0758b9f04720a7c068821b04121afc1d882fd030a07bc047818b1c36194402d812f0d59062e3858305035904be34d873d025e062c19286531afe0c9c67e88431a06321c2028c4e83df0ce41f783a28317217439688570fd6206c39e812f064a194c193817b8ce616ec23c8c72825f1cf43244103807608c411d82390426086c10c91e502060cac3d8876d018602fc0bd832303164b2417f80a70fce10bc1b784350a4a08a41c386ed06f204bc0ec89bb04ce439c8168f2f20923e3c84190eb07b607ba1c3c507026e045424f89bb0e3a481a0c5c3d50076390c191817b02060cac05f80c304361db410982190f6208c411d823901a2082435f828b0a0e04dc2a787bd0bd6062c1c382c9161e14921c3c36f014d062e09b850710220e1c1cc8829064e062a1ccc36f0b3a38f21c3c5550026343402a8806864705ec148c36d014d083e61c8291063e083c6298adb0a8a296a18fc6070c1a29845718c530a890a462ed8c5314d21514576420f8c160a420f1c6070c1a341a0e2c85d0e8a35fc1f3417b8076040c10d821304321ec411d823902f60e941d383ef06b105ee01d81030656) (ReplayFast.packedGroup 6 0x10f406381031c9203ba033c28105be0b8470e808702c10136038801d1b661a4400d8059004e05b407b8365009a03f411d806681df1b7442b881b0fd603ba033c3690b460f2c8a2806f07f6019c20a911f0a4a391c5a440fd80b236cc348823b06d2168c1e5914501ee009c1b2802500de0fec033911f1cda017a026c01d00360164348816d01ee0134079c3390e8605ea026c01d0502006c0b68059004a05fc171824100e2495c69591d305e21a4410480dd003600740b680f7050201641b486bf0b461bd46d9802706ca1ab4360839d1a56474c06886910412013403cc0790f11013602686dd0756215c8a2881b0fd60c9c077c5bb0421037657880cf999e31440978a6c818f031c06e860d112e2b7452e8c3f1ae6033a06ecc8919d22bbc53582ef198d031e0ab860d0183329491a8cc080e3006c2828d2b003a474c6d984ef09860344348820900b2168c012802702da0a0437a80f700de1afc118823b23ca030432680a706ce01c436a8667101605fc1d182e3087a09040638055034a343c52a863e818f155417881031872065c06380dd019e01fc6b940dd95ca182c57740c78496055a060c5a3004e1bd435f80c1014e21ac1b383c703de190429d86630daa199a060c5a3004a009c14082e101821b54333817e81830dac038c7670bf901162d18642803b006c07b806f003a076c0798baf04f5007600d806f003a01c425f84c3003a01c400d8d2b058e0a8c34f919905e21aac153820901ee08cc2d1802500de08c411d8e43008a0edc38880c7038e05540be82ff033a029c5fd855506ce0f1c9148305064a194c19380c107ce01547f69193179503065fd82f126920e640cb818f187215143a2874b0e5a1ebc0608acf0ce903066858aba80e30a8c34f86ab054e006c07b823306d213bc25c806781ee08ec03d8408803b006c07b8233003a019c11d8e4300e2029c1b383c727621054182407185fa0562033c01d003603dc119806f0e1201162d182310476390c022864706d60c5c19080fd0745011601280271c8619aa00ecc3b0d3e1aac068801b01ee08cc2d180270dea1afc00e8251003e029c1e380451a662262022cbfb003634ac07b82330b460b1c61d869f23320bc4355806f06ce0f1c18283250ca6198c19384990c0a00ec623867310821d2419e85ab0b2500ee5fd86c301b9007e34f86ab06d213bc25e82fd1ccd007661d869f0d56006c07b82330b461bd435f87090e7a064a00dc03b0d7e006c6d382a7054636cc10c86a50d3e01c41f9887d23320484045801d003e0ce422684070772029a00fc87d0e32194438981070a4e08242618577047204a44f0801326920caa00ec01b00760a9c10c8db3054621f434f91991b4e084c022807102420fcc14286ab06ae007c07780c1003a278411c8066820f029c11d823906ce112c1d3401d8a360072077c3cb12190306261801d15e22784060823902510076104871926920bf418381c705e2083c00e401f8d521a7c1b5861f0ece17e200ecbfb070e03bc4ef401b8036086c109803b0d7e0074299801f047608e4083887d014e0e6c1b38266820f077c6c482190e321afc37a835710fa2d9404780a7109e0b5c1e382dd23ee1074182401d803608e400e40c193c2071c27380c081df305c5358ccd22c23222073c0d107a9030665b8c5119fa322c0cd8a6c807b411c09c8fbc803b006c10c803b0426011408380bf23ca0a7c31a821b041200f440682e105c60d5c053824105ae054c20580ef0fba0e8c178842f06de0bfc00e80c1126e26e44a7812f1329030600d821b0076084c022829f0c6a1c648f2803d101a0d5c10c8107017e0b8c16b815301de1f7417080a7074610bc1b782ff003a082435f86f9086a030421b86410752139c178824101a2360407383e10ab1039e1d484c301cd00760ec801d187103be11d801a81cf1b7442b881b0fd60a9452286a3131e252447480ce81831c4431d92130daa030201ec01b043200ec1098045020e086c11d803d01ce08ec38c82fd060e15d45a280a681cf009438c82d7075215ec2988358816f029c16b836f074d00f600d823b043200ec1098045020e030c05f821b01ce02dc077851f007903be38c8577041502de38c8573041500f627387dd0daa130c8f28107017e390c05b8025053e18d410486bf022e0bfc2bc8d19014e00f4077835906ae169c33285e10c5a0302077c3a3085e101c4f0801d187203ba01ec7dd0daa041c01286bf007a0d641ab85a700260ec4060403d97f60bc41d1842f080e083c01e41178fba130c17882090e32160421e844d02d2045c4f0416997f60bc410781b8822f083c0ec40e78036086401d8213008a041c17e84c30426011411d87dd0462034438c83070ae615e42bb80a70dd60dbc1d185fd064e198c01b80dd87ce02065fd83df191501162978045043e367200dc6bf18761aa401d86ab05061a44155869f0d4a21f4482806d0086006c382822b2332094406e8121022e0bf438c830716ee02dc05382d7103a0ea41d086050c3e08dc5878437085e3464324818103fa020407389db13c2090c3c5887a81cf2d0c203801d01ce34340b4824481cf13540734181880e11b4077897c822f1a4417e811681df00740778c5082d300740898c2a822f130c01d86910d7e30ec35486ab05060aac34f86a510fa241403680dd0242))))) (q (q (q (ReplayFast.packedGroup 6 0x1643488db3004a0a048a3817f008a34ac068820907a9009e01d801b003e474c00e80f701c2016434880250502451c0bf8d2b004e1ac436b80370daa199c02f81e904c626dc5fb92c10549017e00d8d2b003a007c07091d30d2203dc02c8db3004a0a048a3817f007600dc6c086d7004e1b5433380d10dba215c40d87eb054a20ac522870305de2b7201dc01b003e474c00e8e59073a0afc00d8e59003e0e748e9801d01c2016434880250502451c0bf80451a56082401d91c30bc2013402f8af105de29943198a5a80bf2bb41778a68809b0bc43a287970e5a01340338cd7054230f2026cd0909c633e2022c3bf018d00ee00d8e59003e0e746c08d2b23a601641b484ef003a0384037803b17ee01148fc82ef1335011600d806f1a56007400f80e123a60e74277805906d239641788d8100760a04348914702ca36cc06882090e8a1bfc3cb877300ce266c44b8198807736cc0688691041203bc36e832710ae21741d081150e5a10f4338825b10560b3c69f816705de2b5a00fc03b0036007416380f7046601bc022880f003e20bc695925718260134104805f07ce343c2f08a5500e10136026803b00360074163806f008a203c695925705e2304c24c80810c0a0272040c0130a820e02026c01d003603dc119803b058e01bc022880f003e20bc695925705e2304c026820900be0f9c68785e10e8a1cb4038860507f610f433a407185e21d143cb87470f2239f403381c3181233bc1bd8cf480bf304c0098d810dbe01c402f406789c644f46208e0b065a31e202fc013182633ec06a806709c644f41968c80809b006c07b823306d201bc022880f003e009c23482a718761a7c25c84bd05fa39b40b883628077006c07b823300de0114407801f105e009c23482c7003a34ac30f804d03ce3154151884707d614945bb92c6803f006c02292571a560b1c178806f101e03dc119801d1826007c104803b00be004c6c086df010e01c604082f118261d1c3a287910f2e01c463791f919ee0dec60540718026138c6428e0b0ec5017e1f38d0f1a1a33f40f184e28077304c1b5861f006e0e941f38d0d19fa0c9c501401f808a006c07b823300de0a9c61d803b06020bfc00f92c68077006c037801d01ee08cc0228c3b009a1aa434f86ab054e034492b8d2b058e203c093805f057e155401382570cca00940c182f1182600ec623854107ce01542f08d1b2122097473e90c3219a412c798841304d206f401880b1025500ee2aa866505e2304c0e2803b0f4a0f3c1938c132692221c36f87030dba0eac19e859313da035422f885710aa0c942d784650cf2178a026c6a90d3e0dac30f804d069a0e9a02fc0d124ae0bc4609806f052e0da40a8911b07f60e84302832700be01c404ec3e71a1e178473b407185e2304c04380710103220c8fc40718e8a1e5c396867317da494c32a8cf680bf304c0e286c30101011617e801b0a0a0b1c00e809d1a5613bc02f80f7046601144178c1305e2130c104807107ce1d1439682f71a1e033c2f086730cea30e40e1831f087e2ff413040cf803613bc02f80f70466009c234836b0c3e033c09f82a2819f0564385823111320c5c344409d803603dc1198027008a11a469582c70a0a0bc400e82a71876363c17e882f0a0a13bc2618c1300de05643858899063a0c5c1e292b9089e01341d18605038a0e04040c72d1a1e17843394045803613bc022805f81ee01bc085404580360b1c00e804501ee08cc0138257041213bc2aa85050986017c332839f00e3304c00993490dbd017e00d8d2b058e007402284ef0a0a0bc426180f70466304c037836b0c3e167c01b83e700aa34343a587af00be0a8c34f804d0c2a194c21681ef04ba0e8c1f2832724c6196a02fc01b0a0a00dc1f380f70466167c30f836b1a56130c0688081064e08c422383210d11011600d84ef0aaa007417e8044809b0dac30f9286808b006c6c782a701a230ec69582c70a0a13bc26180f70466304c03780a702b20d9c384870b230e011424c86650c0a0e5c1c8843b0756103c4438136808b187c01b928707ce10b47c98080803b007400d80590b46009401391d31a5603dc037807124ae0114026866707961b5430f835518aa211c02f8711082a32ea026c01b1a5601340389257008a00748e9869100b236cc0b6828100de4b1c04e80a705c60f1c12080c705e208242a080cf23f10116038801d003601642d180271b6603dc1ce836501ba0f2c07e804505ba148c292871101e721443204045804a009c02287110231037600e801b0502016435f85a30dea03dc6d9802706ca1ab41ce822f009a01c43488209004a474c0b68d2b02fe0b8c170824101e6495c178809301ba00940bf836924ae01bc08383fb082a0bfc178812702c212dc5f691f9133601e463e82ef06461584081410785e218145f691f913360bbc08184d118c604bc612410399b231b465e8c37065a319a043cc8909a233a2033cc3309a23082026c07124ae007400d80590b46009401380f700de0134033866707961b541b5861f074e211c02f8711082a1902033c04d00e2495c00e8db301a21a44104801b00b2474c0b682811a5601bc09386bf0516155403392c72376027405382e306ce0f1c063808700aa3e2c795833f0405021e9a48086818f0ce40bd40878482155492b82f10dea14ec18186390876) (ReplayFast.packedGroup 6 0x162449c82ed12a2083403f801f012235820f7c7db16a905a60b4889d02d2006c4d6416982d218344c8809c82d305a4730820d276905a60c0801b006a2d545938a0916da07bc0e5896502d21bc433d8b4b0dba09d41938ab282d3006c0b441ef8d62506c9c5867b22950606064818103bb4f0c0e8c01b16b906060ee86cf0302077401a813e8303077401a801b03d60bb417588fd030207444f341eb9cc208340c141dd80362b3400d803503b32d5459a8217164d0736037932a816f02440004035803600d430280c9039a02dc0e485e7085601bc961823e839b00d406481cd016f34a44b34035806a076430f806f0a0202da04ec01b16d901c6106807f1ef100d638c81dd0d7a14bc01a84c303b207842f3806f02c24b1c25b84b309be01c401d83b1013907a615c82bb099e2be201ac1dd0a5e1c64279809103b2049c0f0806f258e02f426f838902fe01c401a90471f1a216c84041e785720aec26a8af683bb07340ecc01b02a1073600d81e100de140446180bd02c2492c0e692c7096a0b5c1d041cd83c201bc0b085830896125a0e2c5a5095d00e600c803883270acc0c9402188ba00820dec34f0dc506e641185b8834b185c5d5419b899218420ccc01b03f5065e17482cc832b189447640858dee224203ec08500f9064e1368222831f47ec9298d0081d703ac26584d7135d060e5698ab1042e2afa0bdca0900fe2c9a0bbc71909d64e0209bc6b1026e215c36e867b282d04de3f5813682af04ac69f412f8b920e542e2410d821a058a095c0e1154d04560ef853323dd037644e819480e30e4403840c98d62045406e8d4301c2006c0648af308de1d14396812b17d2054c4d98b94819303746a18115003604ac15b812f02ee038415b86c70d621b7442b80c901c22c540ee8748825f04ac00d80dd022a350c07086c7056e04b40648afb02a5032658a8d3f0dba03240ab885d0e5a26ca08ac0dd11ea063c095801b01ba04540c18a7d0ad2130c0ef853310fa1ac40bd8bc1152e2c245ca82eb0db21d1c3a58ba510061ebc097418391ea0adc36385690986077c299887d02f61b7442b87eb100a060a0c7c0dd0d761bd43258b64830b0c9c0fa418396d22cd45a5812f164d05ee07081df0a6605e48f6884e82ef14dc96f874f12a905661a581f482af29cc1738b0a825b05dc096412fa83209fc872411583be1aec5b286a10b9247841a040c9819229e206ec0dd1a86006c09586250122055c08a88fd025a34dc0bd82b7025e0adc69f8ba11436037c0f5412d96d22cc45a88b050dde20fa08ac12d022a03740ab813f856e2d32096c1151aa6045406e80910c4a350c09582b7030a04bc69f812d1b024d242ca8296825f1bbc6bb8a9100fe286208ac0dd02ae350c00d812b259e2da409f84c302b2060c03781150caa15040978bec82b30604268815913fd060e0f982b90a3106060c782ed05d627a20abc19302ae130c0488d4301ba006c36b82b703020aec0c1892d12d604242af89148327055c2618d4301ba006c5dc8151030718940f0806f175e02f4097803b003204320c0c4c30ede2d0a0abc13f113a04fc6a180dd0256060c0ab413f9a86006c095818125aa1b7409f8a08831f29d417789fc830b28345c38b8f01be17b20c1c183025a34fc6c0934909d616620c1c2b714f906069678169a5aa34fa0abcd43217603740958d3f1b021b1c0e681f527262e9206ec157098603720b3c16705da0bac494416792760bbc495415985de06020abcd43003604ac0ab88fd11ae15f469f415782ce350c00d812b0306055c45e86dc82af056442b815702d1060e00d812b0d62060c6bf86dd03ea19ec3638153064e287c4048a9683071ac442b8183030a28dc3a4418593ea0bac504418390ae060c09fc8590d6204fa0c1c6b10e92034e0698a7c83030bb453c417d856e2c420bdc2b7172105a635887490dde31320b3c625069613cc40a4159a6d227ea0abc2ef05da29ca0a9cd6516a9054636b9379268d04fe37d85e905da2a0a09cc3c305ea143421683d0826f244c3a4413589a20c2a097c61717561c6a095c605220e004a02ec6f500b903f607e8750824343fc12941198d621cfc69f87ed0cfe1b143638473172d045e55e8ac7098a2b4208ac6b11ced03de07b8ba282171a9c32040f781ee2eca083c10717661b245ee41078d961b3465441038b2217ba07ec0fd09ae132c4a240fd928e133c56140f7898a2f2a077c6050f1e004a075cc97099e26fa073cc6b065a30d206ec34b0c4a205206ac6b3103d033e8c3931080bf016c02f8028818f35ec3ce934c813b07fc11f40818de2333a03cc019007501c61c6858480cf320c32e8bf280bf0b641db4059806204d2026cc8925e23212022c31d06ce143201dc22f047d00de03c8a54804f11343269128804b1bd4412401f8d664d5a00ece3f2615006e00d801d1db214040378819047603dc19782d70811007600d8d2b003e474c9cd801d01c201643488db3004a0a048a3817f008a0344104803b004e004c65b8ceb191613141ea4027804e007400f80e10036016434880250502451c0bf804523a64e6c69580370d2208246d991c30bc2013403380e6806f009c00d801f23a6007407080590d2234ac104806f0c36187c1b5803709860e94193805f00cf0c248fc405fa38603aa01bc0270036007c8e9801d01c2)) (q (ReplayFast.packedGroup 6 0x7ce2ca861908c6032208fc25703e62e8c2698bca80bf017c08f417b82f62a0a13aca1300fe2a32137c0b1015e418a134c05700ee106c8ef41f18e1207c2133c1b1035a02fc668422181c20952060c055023203020fbc1f700360882131c20d00362c1a130c4f3019909762268c6884b70dc436984b084af07cc4bd425388260f6c3f840098cde002439887390f7e1dec5fa86130c52004a128c2db1c4901d603a909a80e701cc9fa423f8c9608fa0abc6b302ad092e31580c8849314bc27b88bf05520d0c2424217889a14c46a381c5042e156a122d023048902de03f80b6848b11343b2864f068e2894894424381c22cda063c6dd10ba1cb4063423f8b2e190a119c58d059508ae0108a4911ee24c2114c539075d089695e93ec84470eac017421f85da503210dc5a9006d086689692ca81ff14dc07f89d70ae1085e32683bd08920f42022c64d008a0f0419241eb83d63562109cb6b0c0e2d820f5c1eb1041083e62e8b1905da28aa0ffc1ff15020b9c58c41ff85d60b9455241fb83b607ea00fc20d003d07f622993b311c907ae3d7847483b32d4c9688b32833331441968c8a831f3b347b5905120be0ddc83341838e160c1a0c0c08b0819055e4de913d1f222da41068ade82a70c6c2b64151841a031209fc049044104d630f8a5e818b1acc062412da2ee292c066412b878200a208cc01b0039021e1e083390b460b4202fc13528250076692815100fa21d403e801d092a0074043805e818b1cfc9f8801e810f04fc0ec405f803a060c0ec82eb03d500760a8801d26b201f200ec15104fa01f400e81db02a1007600e8150809b05d407281aa803b01f429c80c500be01f40fd804d0232039402d81ff003a04ac19c83f9049e1d9c439401d80be013403e81fb01ca016c0ff86530ece35fc00e8cc880bf01f40268119010e07ec29c806f018a039402d805f016a442c0fb823f0a8e0e44963408780fa07ec0268539018a039402d81fd0256029c1f78199077a0db43a6843b0ca62fec5538087216e2fb2026c15100fa0384609804d02a64d240958156809b01f40708119064e0604095812d07de1d34026930b1082206c0c7418180fa03840fe411982a201f408c853903f6060410981ab02ea083a109c18100fa07ec08c80e5041f016c0ff80a7031b19341de842d2681060603e8539018a01f40fd811901ca016c17e8307030207f4107812a830306340c041fd97f62a9c7d081fc8233054403e8539023203165d780c4823304640a84153a43a029a08cc20f0231013602684d102a504b669b812c841f13bc03780a707de083a08cc12b01a20462095c1ed056e11aa08cc07d01c2304c095811882d7187c0b5404586d60112108c53907de4074053420f86da0e82101c6991a9907fe94f8e2b049e00a20fdc0f1052506663268557241e38220c6c2f5016a21448858e4303990606326853907860bd46c285470a424224053841523ae2cbc9a041398de60b943a4407d803601f4306892300fa18345f4407d803601f40ff82b7031a06040fd813902a5063603e81ff056e06040a88b3509a209f40a9407d83fe0adc36381810d660544504807d0666054c36e885704061b7442f87b910ae20140cc8b4b0de2063469f407d83fe0adc36386b3166a282436e885700fa080e5b4856b150501f60ff86c7056e07ec10181530302193436e885f0f722cdc16a86f100fa2d2a101c1ff056e1b1c58d8a090de60ba469f41ff830207ec0ff8b09143e0bb40fe41ff979a2d342658867176907f65848cc908f62a5a0fdc15104fa06020f7c7191189077629a84fb111506666ec84f30331074e2c48040838b113429883451a8e13cc9668d130b0a145c8dd84068273132c09c418d831a04e64338b4080fb01f429582f50ece04e20ccc3c30c9a219c1a287690f2501f635385a30b4a235403e834909fd06062d4801b033206049ed4199964e06060c0860d13222b340c0c18103320adc01a82090d624e0c54b807f047635dc2a24199966e071401a82090d622d540ec81511cc2132c2618b4100de447422c87350412138c5b486f50d7a06643698b6303a62db20e2cb37006a08240a88e6103c2130c9c18a8300fe07140e4843d00de3e7c3bf92c6838b082459a9343065a359c89e4181a71a28220b4c1e109ee1ca2049c287038901c61d68f84806b00d406481dc806b05a436d8169030200d404981ef00e230dc26b84cb132e30b41bf874d0856113a0f7c01b166d01c6049803502d2060400d86b103de187c0e68091045a21dc0fd82b7152e01c450f41fb96da2d545a5843f0d0107be00d81ef09ae259449c89510c3e024403840938036024c9ed8b26812707fc44e81ff02d207f426581fb0986060410186f1042210fc10980931592083c649409388b21cd404993b5041a47fa109c6f113ea293c1068dd51c020e346fb42118de229ac5778ccd041f083403f8dd5011a3582101c6b1056e2f7c39f87cf1c16083454b41ff82d207f426581fb0986060400d86b116da28245b18b4100de116488e873515060bbc0e9c43f14122a0c049817b0f162da402d81ff0de235dc6b681d3169507fe21f8f910e9639f419387ab0ca636c4993871125d907f601a81690986060400d8b5519c2162452982ed15a6083403f801f1ac21bc40468dd5197907ee01a8169003607bc26b896513aa) (q (ReplayFast.packedGroup 6 0x1dc11b8391008e06d43e080511e1e3be48018727056201d460f82c080a31de48ed90a30efa1e04928865720063bb2023cebd24a23aa2016c02501660034007841b062201bc00481db024e061c04a91950aba15941e681b7036a06cc01684ef009e056c4378ebd03423a0c1ee804723b6494470f8ea9046e3aea023c7410fca20e47578443072205ca016c06f24ea21840b881db258e05840b183a1276235147628f0507ee12dc312918d04a20c0441883fc804b0034007841b0622015c03792750012029c21c8f29008e1de401284ef276208ec11b8ee525e63bca012c127030e02542ae806f00ee05c40ed804f02b63ad40da802d039e0c04055802503423a2a023d1db24a2387c77982371e4d0096078806f24ea076c0938ec3004a06b42968554804b35040d3808f008e00941d18221046e3bec40b8ef2805b3ca40ed8127030e0c1c78185550e1209c405291a7040a02ac77d8e8b040e0684761400f80de49d40048f13016601bc0068009024e061c0538435001e073c04a81b50aca3ac478a84ad009d003e21a80b300de21840ed812700361de43e2800f009e12b424785d91e2a4ec42b284db0c4a00740c485b0801f1dd421a84391e36049c0c3816110e23ac428084ef036a0a142aa8d1d1d8205e413882fd1e0100360048171001a01bc93a8f10801b003c0048171024e061c03784ef0e9a3c7478f88510aca3c8c04a800d0ef1003e037804f001205c4093818700de3c7475980b3036a073c3bc800d05f23c8a006c7cb00364944778823700a23c82004c12703b605c401692670e6e1d640c3800d012a15740e781b3036e1ccc8f4873123560024030804f014e123c25b84ef07ee2ebc25984b5023a10e49d880f1046e003c98d8065218e410c72582fd04a220f2032c061030e38e42b28f83033e4112007c86d001e3d9c39190e0801f43542b290d6801b049c0ed8171005a0024030800d009e029c27784b508724ec4837907b046e3d9c82a400d824e076c0b8802d24ce1cc48d5800900c2003417c81db014e013c21a848f263641d2006c187024e076c0b8802d24ce1ccc8f4800d1c721cc48d791ab00120194030806b009e13bc25a83a12762003c6e791e10806100411d823710d64134829927b20bd01ae09392670e6246ac030931b091e013e0928863002e09ea006c12703b60032016c0af016241dc006c0a7086a10e4838907f062200343db873b00d2000c018804f209e08c482b400980c205c40ed818702b603c40048099015e02a4058829120ee3dc40d0808f014e40dc1ec8435087241c483f8311001a1f0c8d688e11c620ed416286290c5e095482e400da566387c82b823720f900260ed806102c2056c0b88127030e006c93387310e661ce48d591e90ef6002400681a1014e0be40398435005a41dc7b7906f12de41a41c8907900a3174c3378613003a183a016c00f005a38e4041907106be0c448358e1f072241f2007cf6d06223d9c70f8f69046e3dd2006c00d03b606b4296853300c205842778554801b0024006812724ce1cec3c0873100d646e40ed806102c2130c0ad80f102e214f40c3808f014e0be41ec8411086a003c83b90351f9641bc22081bb017604cc0b7849b0625003e03081db02b603c404783d9034e0c04179812724ce1cec3c087310f7601ac8dc91ab23fa061c007809f0622428c98d8051076a128c24d8b3b207637842c682690e5620ec7188247084a09ca04fc06500c2373c819886b1076100c8298237074501461ec831121460ed431486550c5e110c82e814f0441003e7e68fc91faa110c18890a30caa0ed2004c12724ce1cdc3ac873323d21cc43dd91ab03b601840b084c302b603c40b8853d030e073c41681b300123ed405382f9086a2cec0078fb3011e428c98d83d90bba0ecc3fd4009824e499c39b8759030e073c04f882d0e6647a439891ab03b601840b0815b02e2068405382f9086a003c80d90211eba40444b78f6720123f9c1c88231203e3f6c2e98008801f003c7b28f5b06223d9c70f8f55046e3d8a007c02d01063d641ee902720260c4470f83912049003609392670e6e1d6439991e90e6246ac03081db02b605c40c380a7086a10e400681110342003c41681b71eae3ff471c8ffe801f01cc00781c11f963f3471c8f52801f0184830905f031e0c4470f823720c900360ed80a7087210d4208812724ce1cdc3ac873323d21cc43dd91ab00c2056c0288171030e073c00681a100e6003c830905f20c63dac68e831121460f7432c83b480e741ec7bb802d1c6e41fa007c05104e2175c68e8f6e801b049c93387370eb2061c0e781db060e029c21c843508221c5c384873b0f0247f4030816102b603c4072805102e2062c006808f00e60f649a082370326003c7408fcd27ea3f520c9d06320ce41943378442801f499c39b8759039e1d6c39891b92356006c5f882af049a0e4400780bb05820a3481b90392066182c3f0400d852609bc14881930f660032149d2670e621cdc8fe91b90eb2073c149826d0c023f2c1348fc885273f1441d903080e701cc05780b120ad01ce02892670e6e47f43ac81cf20a2415c817807320b50a4605780b11f990a365f3801d17a50a163bb91ad0ef2471405d813302de123c141c5090aa90a0620a84390b0109fe16b836d09ce0e9a112c225257a281a12bc6232399) (ReplayFast.packedGroup 6 0x66a07ec10301fa014415a8b690572025430d8b630f162a0a081c051056a0ae404a861b0c0e2d8a07ec051056a0ae404a80e301d61574093862722ce4664091869d1682044c07e9025087e2c9a07ec8470a1e40b464790a081d7014415a82b9012a1c7c5aa405180a2049c313802c80a3049c02840c987de05aa04fcac702322b1203ac45b2501011619c804480e3083410c404980e21dc402440718a82006c024809f099601c2010c5350042040c1a8864f01f2375403a409f8092130c04f80c9069608543128195043a0aa42ca9148813f046400d87d880e32d5415b80708093004c075804900361bbc4aa811d0dae0bac07e40498a36130c03080c90a5e15a400085bd0b7e027c0248cfe823b255415b87db03d217944b640eb81d6046408e86030a35047664f84cf139101de173913080e301c49cd8bca80e313ec08c8bc30e9e4a141a58077176e0d4c3128de500de024452f8b89178e0fac13a8070822b132c98a4111899a257a00fc589003d041e1a8810314920126024806580ca1232064ca49019104163e381068073008c01c40078cc6001a06cc6ab0241035e35981b8818f1adc9e3400f868a219c226800f230e07c2061c01b1622031c5ff939b0185031e5bc801b02f9030e4c182b516f102ee1c584dc816f12845c140b38c4a23ba052c0a51529011e02384f909f62782023c4fb008e3794030404789c213ec4da84fb0d8a276c27d84c300261b7400d896510ae13cc3778d3f008e2594175893f01c2059a055c01b056e2592054c45b0a3e36d49e9933a814b098c5ea40a3845a073204fc52f09e645ec6ca409580362dba036c02d00da0ad400089c480db000400d8b54805b00040168bcc80c3006c027402d803600b4028404f82321e7a016c01b005a25f435c8bd716121acc8e791cd0e2e1bb45ef86c10da216245da8be90c0e13e45d280db0eaa114c2c787ef0fd21fb41e98b950f2e2e14965825f052a04246c5873e805b006c4be802d009e01448e686ed037a499434d84c30716171c2e1806d0e22071c0e587fd1c6a287a028c0a300c225f2027c97d009e0184051804f8dda130c93281bd005a25f4028806d028604c409e804f1d3a4dac75a406d972a2c245d28be9176a4e2c8b68e2680a31bb48e6869b072608e42e3404f972a10fc5f4402d809e14d4028864f12fa00041a387530f1e170c104869b239a027c08f8095005a0aec0098af714de2da417785ec809f0144327897d00020d1c81187530f1e170c104869b239a027c027806d023e00b415d801312ce315c5b480c7160100b60168b0717c64af4377842080db072c32783470f1e408c1878d271152219c05f80cf09864abc29e80a517c61bbc03640a58f8e004c99f406d960e1adc10f405180da14e4327805101474d1c583406d92fa193c29c805100c30aec5f5400180021f7402bc01b255100b60168b3280030004274801b00ae027c273806d00fa0aec15c879f0c060184084809503ce259c11a8fa70c160754580406d800213a400d87a9000213a45f5406184fe029a000c01b0001003e2798dd9042d00063ee80010f52003a01ec2090309003e00087dd17d5000600080570fba027c03e82bb0572003c00d8aff021202540f9902314de2bd49c18d22801f006c15c82bb00ae01f43018afe8003015c000801b001e01f415d8aff007a180c57b403d8036000400782bb15f22c0402b81e90fba027c8d887af10be4c544b3400f8fba2fac000c7dd0572041c15a8057013e006c59f8113001e2ccc479810908a646c4264903f0fd21fcc29e87f50ec2129c1ad80010036341c02b8b6b0a9a00f405b8b24807b2cfc229844d048a0e8c5ad832703d5000600d82b9056a027c38c80610296071c2a691bf000201fc592853125d1003e00d82b9056a1f7459f81131a0e015c04f84f30a5e180c2fb8b5b001e36b42c4902b029205040368f9d020a46fc03280bf1ec60c9c01e81910dd1027e04f82b50572006c503409f943a0aec00d89f6812b036406b8af680af029c16b87dd1b120bf47fb84350862077c299871905021be41b98ff7082e130c0ef87190036027c02b80950e1a1a4c320934103ca0e4c3cf8d211399027e1b984f303be14cc08a817501320e8c8f0801122dd026601f8266812b1be402b84930ffe1e7c5ea81af16b5022e4cc80c881070c9c0774077869603ba03ac08b262101ce02180bf03420412007c513001d01ae78c927304a5019e23581d880cb042408280c30909015e35d822880a31c5c10191cc809f0c3c4648382808f1adc09c402d856a2e8a012c99713be10fc4e240118902454a007c21316b500360e5856e800b00640a240038846177c002922f0022000c3f18360801301ec0b881db0012003403792751daa3b4c768841306220be476e800f1db608ec11b8ec725e63b22007c66f1c3e174c9d087c902321dec309400d85f2076c037800f001a00b43bc91db2636123c96390a30eb20094059841b0622015c93a80770012049c027804707460c9c02880a3036a3af470f8eba80a3123c3b885cd0f4e476c0378861273601449288e1f04d64e72028c48f009e076c96384c30d9217340b881271aa23ccc75e85d50ba2126c118866d045e3b9c77f82010c920384009806705860a3c346404789861de48ed90a30efa1e043bb88e10f4e1dd4059841b00ae)))) (q (q (ReplayFast.packedGroup 6 0x6c002812100310016010800500c1008604a80208033193c0028019068a14d424280cd00ca1a9c90c4021917600160108019000a00e407e83450a6a219c27d8a4101f6121406884510046193c32680dd004e03748e086f10e961d1c37f873f0f6a1eb43d1802f009e010c028829d04ee02da028c0a5041a16b430e8ac6808703140a88043014a1b34563404f96aa281c58c92eb167d010e39f87cf0e8e03140a880a515d209dc14d402f99ea2d6c52d8c09083e2b6a013c0fd0de2046402480130255008e01780270232008c9e1402f804e290407d802100720064358834501f206041d5800501ba14d427d848508a203f443390a1005d009e52080fb16de00e400c8345148203e40c083ab000a03ec06e853509f6121422880fd0d6e00bc010803910ce0152011c4fb0455008601380230041009e384864d0389008e226853502750086130853504ba010c2798019003604b200ccb9f003200340674019816604041a286e1001f013c45d4005800a003c1a280a104220382007c005068a1b840d18261089a19f401380ed00a201cc0a14005801e00e407e86f110ce0084327864d000a04640248013044e006c50040058042193c01c886701fa015401189e119fa1acc02c80190986001406640598036089200cc6f10e92204c675916b14d90016010864d0c9e008c01c83450a6a121435580d9028e006400281f70d21008e01c88670042193432780fd0de20d1429a84fb148203ec24291c1044a114439f8cfd16de32dc6868beb0b161872010c0230072219c01080550036470445d8535068a00e407e84fb148203e42428451044a088c0c040238072219c0108555012a408c29a8867032a18940548d268043219c9a481190d6200e407e86f10046012400986dd10b2008400d8a010e7d0086010801b00b1008627d802080b314d4090810680470d1401181dd09ba018201cc1291bb100c606f829d0412189403781f5007200ea007c00f04c1008e2d28023049e050c05a817e803b00747ee400380b208dc03e80f3024e016404080b1026208ec04892c7014e130c1c88385072e00c46fa8d2d1bce370c6f78ded00061cdc701875910a2075c6fe403181021ae4082812700d600c46988d391a76018c6a74031824e00c40348731235e02bc0428dc51b9e000c6f140af9c2205149188e6e810b02bc018812700d21cdc3ad87590d7a020438786bb0d721abc38686bf03ae0214004843102220f4401a8d070586070c09991c30272083465181fd18e9021673d8e171ece3942035c41101022144219806b0d1e1a5c34a8693010a03046a4406b806201a439b875900d6373c72581d71ca101ae01880690e621eec8d581491bae37346ee8dd310ca01ac29f92a6829300c434786970d2a1a4c042808102920304734414980d21cdc3ac87310f76075c7228e5f0e4e18a4332413180de03ca058c61f00b1024638787070a0215fa03ec0f300b2181404086bb0d721af435f82ff03c2076c0a4809100de187c11b823b1a2234b46cc80a500fa07b4098409180b21aec35c82370476029c6cc84110122029403e8bd6812303cc0938de91b2e379c0e0860104da175c0588d5f1bea0fbc048414983c2020438786b90d7a1afc34a8155029a38740ce8555018239cc6c38067053208ec6fe40598d721afc02c80aa82231a4c3868fae80f710ac21a93b080b301bc040870f0e1a1dc405380590222002403d843508620f441d1835d02910446040806f0ee2029c02c811082931aec35f8715007504463b8806f0d761a4c34786970d7a1a5408880c1010a0eec1e282c9084e4ec41d1835d25fa08bc84a41118d721aec01b8e7880b3020438786930d1e1a542e6836f0bfe4e9c1188415087206fc28e80c11a9239446fe8e6900b2397a060c6bb0d720302040c08101e6187c0a440f38d7e003435d86b9009e2782040c6bb0d7e02040278081029608ec387868f0e1a1a5427780a706da12e4004807b08620f4401a40818d761ae40a5823d029e13bc30286930d1e1c3435f8695014e0db408884b9001201ec218822501020e84079832702ae33f20a7c6b90d7e22ea0a5c6b90d7e02ac0a4c4ef00de3a4405341459c2239bc2ef8e4a82870a1c6ab41418c96093209ec43f07d104e62c4858d19e904ce0ff80e10449043603b89e0817b02f4086413194021c0a095ccb91a7d02ae00680aa8253006c090c00d008d00568c1856d0b36170c00a85c4823f090c553411d8252056c4f041138a4e152c0bb411188c20db42a884b881130034044410389ea495a07ec0fd199e495c00d8b4b178203f4667850509f903f6984801b169502ae01680ab13c102561458094819f011c06640a986a2193c2e5878f11de0c3c05480ce817f100c42781b1017e0042075c64d077a0634320409d8d661bfa044d2570a0a259203bc01b0019014629c864d2682103c044812a801b014415a82b9012a495c07e862304ae1a7434d86d12722027427c8051056a2d0408180eb087e157402882b515062cd435a8453022214f4850800d10261ee43f5807723622c6c9e28a08801b03ac21f8051056a0ae404a925709861c5c9c5800d038e28246c1820a8207014415a8b26813b014415a809c81fb014415a809d00a20ad45ae8051056a0ae404a9257020603f4313916709f2049c0848b35241628245a08b371b16) (ReplayFast.packedGroup 6 0x26cc01c86050cea194c02680dd0b9e0102026ccbb0e420eac36981270a21011629c800302ea0594017801b01c200a4378805d00e6031c17584550f6a003404b851500ae049c1d581fb00b6191c127808707f100be00d80428053044c0174007811617340f180db011619cc42087eb22b201ca001c0e10286029c04f81ab06fa47bc030800306ca00d402283f88007038400386d5009a016c0148003063203aa04fc1db00690136026803480c31aac02283d6805f00bc37c8022805f043407080a7023200bc08e8439021501260888117023900e6045843f010100be089810d023d0026004827d00950026009821b003603740098009009200e404f8b6d003a382c0178823025a02a201cc01b01ba018401c804280cf21d402540618096006c43a80d28073004c2c4802f015e0294033806100720b4a057c00904ee086403ac20d00b9012605980af01de02c4175821904ee02d201ec03d009100e6033807f016900ae02180df00c5002600d80090072034438f8c9501890026068916f0e3214cc0ef80090b0217cc01584e700e900ae3c3802a80eb03448b787190a66077c004858100460ffc01f81ab1c3a1c7c07240098012012e38f80348073040c09280d1020600d489181c900ea467a000c0390c0a0ccc0004039807200142274039806a012c1c78038809704ac2148605085a17f4025848301f603d4074822d18c900e61c5812b085210b421580ed0266006c70e80392112109c1a580130d6610f419386e71a9620d43888cbb02620142099c38b02bd04c62c586f101a603543a280ef0f360f8a096c79904c904ae93f834b006d04a60198107090d049e040853f00b104962f38034824314242ab40fd8a3e03f208fc52101f9047629180fc82330f2407e4117879603f208ac54b01f9044e0bc80fc8223119c07e410d8a5a03f2083c52901f9041629380fc8203118407e40f98d6e159a07bc6b31cad03ce35b81fc808b168c022406984f209dc03440ef8162083405940ed88b2139498f4013802633f2073c01301ed0256009809481cb004c08e40a58026029206ec0131a0d036e009819881b3004c0ff40d380260892067c013041d033600980e68193004c62940c5802623ca060c0130bc102f600981c28177004c7cd40b78026470a05ac013172502ce0098aae8163004c59240af8026313a054c01314d1027e0098aec8123004c5e5408b8026343a042c01318a1020e0098c188103004c675407d80262faa039c013191501ae0098bee80d3004c5c1406780262a52032c01317cd018e0098a6c80c3004c50e405180263432018c6b710120c9c018404f8036014400780130036010c02e805119fa08340278c8b05d61adc2f091c300c215a453680df0e7e15148aa87ed053a4dbc13b8327014e03245c940618a02013a028c01b00860174175805080bb004c578405580264cda028c013191601542f086530c32013c00d80430d6e470c39f80010fda1dc42ca8619022617ec07e8231030a4562027c0131916006c02186b70bc2194c8e181330e7e45543f6804f0c32165402a803d00a207d4193847708a60dd402cc013196d0146009820904620a742fd805080ab004c2f086530b2a186400d804301a2037c06d8a6d13c2076c02a821d047208c42fd827a80ab186493581f50e22193c70c403d8d6e1cfc3f6915507be00f4986404f8026006c09980432386322c2f08653009e034406f80db14da005c4f0404f802633f435b873f22aa0124261804f022e083414e805184ee03da027c61f00360dc431e85fd001e01ec9614049802633f435b873f0fda455400d83df11ca4c340078327041a450404f404380262dba01ac013021900ce22d80fc802f01bc0ed8db702b613bc13d80170249004e00d8013056e04640e88013056e00cc0218187006a00344b2804916aa14040f0806f043a1dc426380bc8093004c15b80330086061c01a938316da1b1c0278b6300922a0c59b8b2702f610fc02880d31ae202ec6b640518d6247740418d3e809315742ca8617001a004c15b89650dae0124033874d082a5092024c34b1bca4504024404f80260adc5b686c70c16013c36e811509a2010c0c38033006a003400982b712ca2cd45a0806f0c4a08540a987d0809f004c15b8b6d0c16010c0198187006a4e0c3588859150605ec3128d770bd100ce00982b716da00344b2811907b209f45aa806f009e408c1a38e4d0c4a2d8c077866516d219548698f33006601a43998757066a0cdc18684d12699013e00982b702320742009c11917ae1b5c31280ab00de004c002834b09f6297c1d28429089e131c3b84013974a092c104804300261b6c077832716120bb406f8d1f0d0a0f7a009c043030e1b5c31280ab00de092c10e821500a2004c26e832716120bb45a6813680272c2453e8043030e1b5c31280ab00de092c10e821500a20bb400940438086013c50f405183c2140412480bc809f010c08c8bd70dae18940558875009e0384579804f14fa21d4430806f0c4a004e5a686b10e7e216400982271afe0694923404382321b1c15b804303a200344b2886110ea2d5402780d3166a004c08f82d4809f01bc0ed808b0c96087412680e51cb609ea021c2b7141100e695780fc805f0a2c43a800e8007000c02e4027800626a2011c00316c9008600188308033000c3564005a4fe)) (q (ReplayFast.packedGroup 6 0x265c4ea856f0b1e204c4e787eb0c42498c193878f120d002e00181df03b601dc4e240078006076c00d800d13bd001600286270001001600080090006076c0e380130d6e495c261801b239a473c36086d1001a01b44c586f305ca26d44ea89df2836265c07189a701e616344ed40038002005c30d8627000600fc3fe8079011d000e00091670e3e189c003801723de043414191f123321a6c9cd81230c36004c92b801b03520344007822f001a00b40018277002200ec104813f0b860de400a800b048225441758004802308e409789a1139e08344a8400780021c5c183801905ba05d4004801b2736186c38f801724ae038411f801d0e2202643139199014e1a6c00f864900a610dc1d18011000d007e00087112736459c00d92570592109c1e383a3111e001a00ec0010c861a6c8cc40199066000200bc0010e2e0c1c38f802105f9005600d800d0006427c4ea40138002006c044400f80364a0c004d27f0001001e0d880bf23c1000e67189c48003000c00c8000800b0bec14e40018002020c0038003000a005c00788c7012a47040048127002a115c0cb804500c5003e0018005000e000404a80510006002409380c901b2010c35b8747010a200c1d693f300b1001e0018033000e1bf401a40078006000400b800f118e001a007c003000202540678033020e032400b91c10dfe1e8c0218069001e13ec32f812901a20a7410480a2800f000c002801d006900060018005012a007c8e08013000e005c04a800300860204045808500ba015401c8063041a015c00081350c3e011c03783a50852113a000c07f00060c9c04688091f3e00046b6401f802e000c93e8007003e085410e8209012a034c388864b0b8202dc001804300ba01f433480f904ee03449c4401f802e05640014017806a025400b802b0005006600481690095005e001808b006e010c00980dd0082017400f80490de2034403b8028802b000c0048058800700bc02e82eb00060a2c00b820d002600543428073016e009c01e40158006018c00a80c70f5e01cc01180df1c0e020200ac019002a016200bc0730006018c00c801505d6008c35b80df002e031c2f487af22aa4c3414e827701cd005e0118685053a1e843d780170101006600c808280470064041801500aa1dc402b4019806a006416283288033020401a80030d6e0b94379808b0dfe1e8c13c82c5051601cc013806300ba0a74104820d002600f401880bb010a1244011401780060a2c00c400380ce0a2c00186250156000c00b82091a86014431586b701160a2c00380d901921d1c3d687491082076c0278675017a013413c811b01720594179818323dd0136061843f00d5005e00186250d6e0a2c00380d901921bfc3d18017051602aa001c28b00060324026800f05160104009809d0f46000c00bc069277a005a026c07500250076019810709f604a4242833b021e0072015c009032900a60238128800f001c070401d823a437c07e401980b201cc0138e06802b005400380e1122e00d200ac08b003200ac017800900ba005435b828b01a61cfc8aa80c70f5e01cc03e82b508aa456413b8057064e0a74104820d0026007404d80dd234a014200ac019005e1adc14580d300ba1cfc8aa802b00120054039806300fa0204006827700ae0a74104820d002600c43158084803300ac017801901ba1bbc02886850516034c00480730052004c01ec4dd1a860c9c10480ac80331bbc02886f1002a04043428683005600bc14580d30df20024369859d0032017403982890282004c106829d0f421e343d7832708e6450402f402b805e00241458027805601ca00ec0c70f560a2c0698063007a4b8c0fa84c30e22193c19381ef010a04f40404015820a04540bb8034801307e400a84c700121164270802704b603a4198801510021e0c1b886d30a5e187c4508c64802b009c2708459002a096c1bf80050c3e1d3403d844e802b009c27081f90036007496f917b0c4a1c4406580150155007600d81f90082470400980dd004e0344014873f22aa012400e8b6d26ee0192024c0dd0026010401481e300ba007c021404181b2000c06940298d0a017404580710085009e0fc84e108b21f446d5815d1b42004c19381070de2006c069802701ba162406a8a7b0039009e2708da1020e448c1bf861f004e01ec090402783f2006c3e8800e804703740138050800f000c32586f90046001c0204027818208ca003c0050089000e033805d000e009c17580490a7202840148003024e059404b800500e5011603b8044809301f4009805d004e0834175805b0f421ebc8aa804900ce017401382eb000e03840098059010a03dc9b0804d00e50126033809100260174013820d05d6012402dc277056a0a7402b80d1002d0126033801300ba083417580e10f46455406b80f7009a0332022c49500ad009e021816d0069001e00d800f000e03c400b400780ce44e4020805b00ce038489c804503b6012400986f90e121c44183808f014e47c416e82db03620f1c182802701a2194c00380dc80b7019c89c804501c20fe41ac80a706da096411d82370125011605080448093044c086804902860df41fc404d822600cc07f8537022601240a18837283901060398081008a00bc00d90f500820bac02e40418052115407086f10e961d1c3a287b50e5a029c045808500fa) (q (ReplayFast.packedGroup 2 0x4c35b92570986114c4b1897d13aa24e470382770fd2154c104800f139e350c8d289da801f181c6c581d2801700049cd800900ee269a003c00100ee4e6c4ef40058c360002001c0050002000c0ed9167003600344da40058002001c005861b0e2e000c0ef8005004200240ed81c724ae130c03b89a7004a) (ReplayFast.packedGroup 1 0xd800d0002189c9cd80030036059c03680012736459c4da8001000e002c001801b00124e6c0848627000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35901 : (runProg 6 (evenMask 217) (s35901,get4 s35901 0) p35901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h63 h64 h69 h79 h84 h88 h91 h94 h96 h100 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35901 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,Z7261,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4946,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1968,(R (R Z5571 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2664,Z6395,Z2664,Z2664⟩⟩,⟨⟨Z268,Z4014,Z7484,Z268⟩,⟨(R u121 Z1268 121),(R Z5206 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,(R Z5783 u120 120),Z2177,Z2177⟩,⟨(R u57 Z2942 57),Z6713,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z485,(R (R Z4646 u63 63) u127 127),Z485,Z485⟩,⟨(R u96 (R u88 Z1641 88) 96),(R Z5322 u91 91),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u100 Z2286 100),(R (R Z5865 u63 63) u127 127),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3195 126),Z6849,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4818,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u100 Z1850 100),(R (R Z5428 u91 91) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2504,Z6144,Z2504,Z2504⟩,⟨Z3486,Z7014,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,Z7282,(R u65 Z27 65)⟩,⟨(R Z915 u86 86),Z4969,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u7 Z1995 7),(R Z5714 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u100 Z2706 100),Z6464,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4234 u86 86),Z7618,(R u7 Z316 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5231 u86 86),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2208,(R Z5804 u120 120),Z2208,Z2208⟩,⟨(R u121 Z2958 121),Z6746,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4714,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1703 65),Z5369,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2345,Z5962,Z2345,Z2345⟩,⟨Z3322,Z6872,Z3322,Z3322⟩⟩,⟨⟨Z683,Z4864,Z683,Z683⟩,⟨(R u100 Z1866 100),(R (R Z5470 u91 91) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7113,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,Z7375,(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5020 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z2052 u36 36),Z5743,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2766,Z6600,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z421 65),(R Z4326 u91 91),Z7685,(R u65 Z421 65)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5277 u86 86),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2241,(R (R Z5827 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3018,Z6772,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z562 28),(R Z4773 u86 86),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1744,(R (R Z5389 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2405,Z6010,Z2405,Z2405⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z4886 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1903,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1903,Z1903⟩,⟨Z2605,Z6292,Z2605,Z2605⟩,⟨Z3642,Z7188,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7455,Z141⟩,⟨(R (R Z1098 u24 24) u54 54),Z5049,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u121 Z2121 121),Z5766,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2851 u63 63),Z6664,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z461,(R (R Z4418 u63 63) u127 127),Z7836,Z461⟩,⟨(R Z1496 u94 94),(R (R Z5304 u86 86) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2270 100),(R (R Z5846 u63 63) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3114,Z6798,Z3114,Z3114⟩⟩,⟨⟨(R Z597 u92 92),(R Z4796 u120 120),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1788 u36 36),Z5410,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2461,Z6047,Z2461,Z2461⟩,⟨Z3439,Z6913,Z3439,Z3439⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4903 u63 63) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1937,(R (R Z5503 u91 91) u120 120),Z1937,Z1937⟩,⟨Z2633,Z6345,Z2633,Z2633⟩,⟨Z3689,Z7218,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,Z7266,(R u1 Z13 1)⟩,⟨Z864,(R (R Z4951 u63 63) u127 127),Z864,Z864⟩,⟨Z1973,Z5575,Z1973,Z1973⟩,⟨Z2668,Z6414,Z2668,Z2668⟩⟩,⟨⟨Z291,(R Z4038 u120 120),Z7498,Z291⟩,⟨(R u121 Z1280 121),(R (R Z5213 u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R (R (R Z5787 u63 63) u120 120) u127 127),Z2186,Z2186⟩,⟨(R u57 Z2946 57),Z6725,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z489,Z4674,Z489,Z489⟩,⟨Z1659,(R (R (R Z5326 u63 63) u91 91) u127 127),Z1659,Z1659⟩,⟨Z2295,(R Z5869 u120 120),Z2295,Z2295⟩,⟨(R u126 Z3201 126),Z6857,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,(R Z4823 u120 120),Z653,Z653⟩,⟨(R u100 Z1854 100),(R Z5457 u91 91),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2509 57),Z6160,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z7029,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3799,Z7287,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z942 u20 20),(R Z4976 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5722 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,Z6475,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),Z4270,Z7628,(R u7 Z335 7)⟩,⟨(R u28 Z1343 28),(R Z5258 u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨(R u121 Z2962 121),Z6751,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R Z4734 u86 86),Z547,Z547⟩,⟨Z1717,Z5373,Z1717,Z1717⟩,⟨(R u126 Z2380 126),Z5971,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3327,Z6877,Z3327,Z3327⟩⟩,⟨⟨(R Z699 u94 94),Z4869,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1870 100),(R Z5474 u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2560,Z6220,Z2560,Z2560⟩,⟨Z3585,Z7172,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,Z7395,(R u65 Z69 65)⟩,⟨Z1044,Z5031,Z1044,Z1044⟩,⟨Z2058,(R Z5747 u120 120),Z2058,Z2058⟩,⟨Z2771,Z6632,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z428 65),(R Z4350 u91 91),Z7792,(R u65 Z428 65)⟩,⟨Z1450,(R (R (R Z5284 u63 63) u86 86) u127 127),Z1450,Z1450⟩,⟨Z2246,(R (R Z5834 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u57 Z3032 57),Z6780,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4778 u86 86),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1751 100),Z5395,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2427 u63 63),Z6018,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3385,Z6896,Z3385,Z3385⟩⟩,⟨⟨Z759,Z4890,Z759,Z759⟩,⟨Z1911,(R (R Z5491 u91 91) u120 120),Z1911,Z1911⟩,⟨Z2611,Z6304,Z2611,Z2611⟩,⟨Z3649,Z7195,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3875,Z7462,(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1143 7),(R Z5054 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z5771 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z6678,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z470,Z4566,Z7843,Z470⟩,⟨(R u62 Z1510 62),(R Z5308 u86 86),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2274,(R (R (R Z5851 u63 63) u120 120) u127 127),Z2274,Z2274⟩,⟨(R Z3121 u92 92),Z6806,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z609,(R Z4802 u91 91),Z609,Z609⟩,⟨(R u100 Z1793 100),(R (R Z5414 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6076,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3446,Z6933,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R Z4927 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R (R Z5507 u63 63) u91 91) u120 120) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2649,Z6366,Z2649,Z2649⟩,⟨Z3707,Z7222,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,Z7272,(R u1 Z17 1)⟩,⟨(R Z888 u20 20),(R Z4957 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1977,(R Z5581 u120 120),Z1977,Z1977⟩,⟨(R (R Z2690 u20 20) u36 36),Z6430,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R Z4062 u91 91),Z7565,(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R u28 Z1291 28),(R (R Z5218 u86 86) u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2194,Z5794,Z2194,Z2194⟩,⟨(R u121 Z2950 121),Z6731,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,Z4686,Z493,Z493⟩,⟨(R u1 Z1672 1),Z5333,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2316 u46 46),Z5875,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3207 126),Z6863,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z660,Z4855,Z660,Z660⟩,⟨(R u100 Z1858 100),(R (R Z5461 u91 91) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2524 57),Z6174,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,Z7037,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,Z7298,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5009 u120 120),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u71 Z2018 71),(R (R Z5731 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2740 u54 54),Z6488,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4302 u120 120),Z7662,(R u7 Z341 7)⟩,⟨(R u28 Z1349 28),(R (R (R Z5267 u63 63) u86 86) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2226,(R (R Z5813 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6757,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z552 28),Z4742,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1732,(R Z5379 u120 120),Z1732,Z1732⟩,⟨(R u126 Z2388 126),Z5978,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z6882,Z3351,Z3351⟩⟩,⟨⟨(R Z704 u94 94),(R Z4873 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1888,(R (R Z5478 u91 91) u120 120),Z1888,Z1888⟩,⟨Z2576,Z6240,Z2576,Z2576⟩,⟨Z3608,Z7180,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,Z7414,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R Z5039 u120 120),(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨Z2083,(R (R Z5752 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R Z2821 u86 86) u120 120),Z6642,(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨Z440,(R (R Z4359 u91 91) u120 120),Z7812,Z440⟩,⟨Z1459,(R Z5296 u86 86),Z1459,Z1459⟩,⟨Z2254,Z5838,Z2254,Z2254⟩,⟨(R u121 Z3047 121),Z6786,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z576,(R (R (R Z4783 u63 63) u86 86) u127 127),Z576,Z576⟩,⟨Z1755,(R Z5400 u120 120),Z1755,Z1755⟩,⟨Z2438,Z6027,Z2438,Z2438⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩,⟨⟨Z780,(R Z4895 u120 120),Z780,Z780⟩,⟨(R Z1920 u69 69),(R Z5495 u91 91),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2616,Z6324,Z2616,Z2616⟩,⟨Z3665,Z7199,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,Z7469,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5194 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u46 46),Z5775,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6688,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z477,(R (R Z4586 u63 63) u127 127),Z7851,Z477⟩,⟨(R Z1521 u32 32),(R (R (R Z5312 u63 63) u86 86) u127 127),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2278,(R (R Z5856 u63 63) u127 127),Z2278,Z2278⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6812,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z623,(R Z4806 u91 91),Z623,Z623⟩,⟨(R u100 Z1799 100),(R Z5420 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2485,Z6087,Z2485,Z2485⟩,⟨Z3456,Z6941,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4934 u86 86) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1954,(R (R Z5541 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2656,Z6376,Z2656,Z2656⟩,⟨Z3713,Z7226,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7277,(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z4962 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1987 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u84 Z2696 84),Z6440,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4190 u86 86),Z7601,(R u7 Z306 7)⟩,⟨(R u28 Z1302 28),(R Z5224 u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2202,(R Z5799 u120 120),Z2202,Z2202⟩,⟨(R u121 Z2954 121),Z6735,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z518,Z4702,Z518,Z518⟩,⟨(R u65 Z1694 65),Z5338,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2334,Z5906,Z2334,Z2334⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6867,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R Z677 u46 46),Z4859,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1862 100),(R Z5466 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2541 121),Z6182,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z7049,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7305,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5015,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u71 Z2023 71),Z5738,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2749,Z6584,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4310 u63 63) u127 127),Z7680,(R u1 Z392 1)⟩,⟨(R u28 Z1404 28),(R Z5273 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2236,Z5818,Z2236,Z2236⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6761,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4750 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1739 100),Z5384,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2394 126),Z5998,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,Z6886,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),Z4881,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1898,(R Z5483 u91 91),Z1898,Z1898⟩,⟨(R Z2585 u54 54),Z6268,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3613,Z7184,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,Z7421,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5044 u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u121 Z2112 121),Z5757,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2838,Z6656,Z2838,Z2838⟩⟩,⟨⟨Z453,Z4382,Z7828,Z453⟩,⟨Z1472,(R (R Z5300 u86 86) u120 120),Z1472,Z1472⟩,⟨(R Z2264 u36 36),(R (R Z5842 u63 63) u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u28 Z3080 28),Z6790,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z585,Z4792,Z585,Z585⟩,⟨Z1763,(R Z5405 u120 120),Z1763,Z1763⟩,⟨(R (R Z2452 u79 79) u127 127),Z6031,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3425,Z6909,Z3425,Z3425⟩⟩,⟨⟨(R Z784 u32 32),Z4899,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1924,(R Z5499 u91 91),Z1924,Z1924⟩,⟨Z2625,Z6332,Z2625,Z2625⟩,⟨Z3672,Z7206,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z3986,Z7477,Z247⟩,⟨(R u57 Z1242 57),(R Z5201 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),Z5779,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2933 57),Z6702,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z481,(R Z4610 u120 120),Z481,Z481⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5318 u91 91),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u100 Z2282 100),(R Z5860 u120 120),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6817,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z635,(R (R Z4810 u91 91) u120 120),Z635,Z635⟩,⟨(R u100 Z1846 100),(R Z5424 u91 91),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2498,Z6100,Z2498,Z2498⟩,⟨Z3471,Z6957,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),Z4938,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,Z5564,Z1961,Z1961⟩,⟨Z2660,Z6384,Z2660,Z2660⟩,⟨Z3719,Z7257,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7262,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4947,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1969,Z5572,Z1969,Z1969⟩,⟨Z2665,Z6398,Z2665,Z2665⟩⟩,⟨⟨Z269,Z4022,Z7486,Z269⟩,⟨(R u121 Z1270 121),(R (R (R Z5207 u63 63) u86 86) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,Z5784,Z2180,Z2180⟩,⟨(R u57 Z2943 57),Z6714,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z486,Z4654,Z486,Z486⟩,⟨(R u96 Z1642 96),(R Z5323 u91 91),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2287,(R Z5866 u120 120),Z2287,Z2287⟩,⟨(R u126 Z3197 126),Z6851,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4819,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z1851 100),(R Z5429 u91 91),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2505,Z6148,Z2505,Z2505⟩,⟨Z3489,Z7018,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z7284,(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z4973,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),Z5715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u84 Z2707 84),Z6468,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4246 u86 86),Z7619,(R u7 Z317 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5232 u86 86) u120 120),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2209,Z5805,Z2209,Z2209⟩,⟨(R u121 Z2959 121),Z6748,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4722 u120 120),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1704 65),(R Z5370 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2346,Z5964,Z2346,Z2346⟩,⟨Z3323,Z6873,Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z4865 u120 120),Z689,Z689⟩,⟨(R u100 Z1867 100),(R Z5471 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2550 121),Z6208,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z7143,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,Z7378,(R u65 Z66 65)⟩,⟨Z1030,Z5022,Z1030,Z1030⟩,⟨(R Z2053 u36 36),(R Z5744 u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2767,Z6604,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z422 65),(R Z4330 u91 91),Z7686,(R u65 Z422 65)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R Z5278 u86 86),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2242,Z5828,Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z6774,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4774 u86 86),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1746,Z5390,Z1746,Z1746⟩,⟨Z2423,Z6012,Z2423,Z2423⟩,⟨Z3376,Z6893,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),Z4887,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1905,(R Z5488 u91 91),Z1905,Z1905⟩,⟨Z2607,Z6294,Z2607,Z2607⟩,⟨Z3644,Z7189,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,Z7456,(R Z162 u20 20)⟩,⟨(R Z1101 u54 54),(R Z5051 u120 120),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2123 121),(R (R Z5767 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2863,Z6668,Z2863,Z2863⟩⟩,⟨⟨Z462,Z4546,Z7837,Z462⟩,⟨(R Z1498 u94 94),(R Z5305 u86 86),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2271,Z5848,Z2271,Z2271⟩,⟨Z3118,Z6799,Z3118,Z3118⟩⟩,⟨⟨(R Z598 u92 92),Z4797,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1790 u36 36),(R (R Z5411 u63 63) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2463,Z6056,Z2463,Z2463⟩,⟨Z3441,Z6915,Z3441,Z3441⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z4921 u86 86),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5504 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2634,Z6346,Z2634,Z2634⟩,⟨Z3690,Z7219,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,Z7267,(R u1 Z14 1)⟩,⟨Z869,(R Z4952 u91 91),Z869,Z869⟩,⟨Z1974,(R (R Z5576 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2671,Z6416,Z2671,Z2671⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),Z4042,Z7507,(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨Z1288,(R (R Z5214 u86 86) u91 91),Z1288,Z1288⟩,⟨Z2187,(R (R Z5788 u63 63) u127 127),Z2187,Z2187⟩,⟨(R u57 Z2947 57),Z6726,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z490,(R Z4681 u120 120),Z490,Z490⟩,⟨(R u1 Z1663 1),Z5329,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2308,(R (R (R Z5870 u63 63) u120 120) u127 127),Z2308,Z2308⟩,⟨(R u126 Z3202 126),Z6858,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z654,(R (R Z4825 u63 63) u127 127),Z654,Z654⟩,⟨(R u100 Z1855 100),(R Z5458 u91 91),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2512 57),Z6163,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z7031,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7288,Z35⟩,⟨Z943,Z4977,Z943,Z943⟩,⟨(R u71 Z2012 71),Z5723,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2731,Z6476,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z336 7),Z4274,Z7630,(R u7 Z336 7)⟩,⟨(R u28 Z1344 28),(R Z5260 u86 86),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2221,(R (R Z5810 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u121 Z2963 121),Z6752,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,Z4735,Z548,Z548⟩,⟨Z1720,Z5375,Z1720,Z1720⟩,⟨(R u126 Z2382 126),Z5972,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3328,Z6878,Z3328,Z3328⟩⟩,⟨⟨(R Z701 u94 94),Z4870,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1871,(R Z5475 u91 91),Z1871,Z1871⟩,⟨Z2563,Z6224,Z2563,Z2563⟩,⟨Z3586,Z7173,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,Z7396,(R u65 Z70 65)⟩,⟨Z1047,Z5032,Z1047,Z1047⟩,⟨(R u100 Z2061 100),Z5748,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2803 126),Z6634,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4354 u91 91),Z7794,(R u65 Z430 65)⟩,⟨Z1452,(R Z5290 u86 86),Z1452,Z1452⟩,⟨Z2248,(R Z5835 u120 120),Z2248,Z2248⟩,⟨(R u57 Z3033 57),Z6781,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z568,(R Z4780 u86 86),Z568,Z568⟩,⟨(R u100 Z1752 100),(R (R Z5396 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2428,Z6020,Z2428,Z2428⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩,⟨⟨Z771,(R Z4891 u120 120),Z771,Z771⟩,⟨Z1914,(R Z5492 u91 91),Z1914,Z1914⟩,⟨Z2612,Z6316,Z2612,Z2612⟩,⟨Z3651,Z7196,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3876,Z7463,(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1145 7),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z5772,Z2131,Z2131⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6680,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z472,Z4570,Z7846,Z472⟩,⟨(R u62 Z1518 62),(R (R (R Z5309 u63 63) u86 86) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2275,(R (R Z5852 u63 63) u127 127),Z2275,Z2275⟩,⟨(R Z3123 u92 92),Z6809,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z615,(R Z4803 u91 91),Z615,Z615⟩,⟨(R u100 Z1794 100),(R Z5415 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6080,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3447,Z6937,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),(R Z4931 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1951,Z1951⟩,⟨Z2651,Z6368,Z2651,Z2651⟩,⟨Z3708,Z7223,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7273,(R u1 Z18 1)⟩,⟨(R u84 Z892 84),(R Z4959 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1981 7),(R (R Z5583 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6432,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4082,Z7566,(R (R Z298 u69 69) u86 86)⟩,⟨Z1293,(R (R (R Z5219 u86 86) u91 91) u120 120),Z1293,Z1293⟩,⟨Z2196,(R (R Z5795 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u121 Z2951 121),Z6732,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z503,(R (R Z4690 u63 63) u127 127),Z503,Z503⟩,⟨(R u1 Z1675 1),Z5335,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2318 u46 46),Z5890,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6864,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z663,(R Z4856 u120 120),Z663,Z663⟩,⟨(R u100 Z1859 100),(R Z5462 u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2525 57),Z6175,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3522,Z7038,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,Z7300,(R u1 Z39 1)⟩,⟨(R u84 Z999 84),Z5010,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2019 71),(R Z5735 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2741 u54 54),Z6492,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4303 u120 120),Z7668,(R u7 Z343 7)⟩,⟨Z1358,(R Z5268 u86 86),Z1358,Z1358⟩,⟨Z2228,(R Z5814 u120 120),Z2228,Z2228⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6758,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z553,Z4745,Z553,Z553⟩,⟨(R Z1734 u36 36),Z5380,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2390 126),Z5980,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z6883,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),Z4874,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,(R Z5479 u91 91),Z1893,Z1893⟩,⟨(R Z2581 u54 54),Z6244,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3609,Z7181,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,Z7416,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R Z5041 u63 63) u127 127),(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨(R u57 Z2086 57),Z5754,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,Z6644,Z2825,Z2825⟩⟩,⟨⟨Z447,(R Z4362 u91 91),Z7817,Z447⟩,⟨Z1461,(R (R (R Z5297 u63 63) u86 86) u127 127),Z1461,Z1461⟩,⟨Z2255,Z5839,Z2255,Z2255⟩,⟨(R u121 Z3058 121),Z6787,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z577,Z4789,Z577,Z577⟩,⟨Z1756,Z5401,Z1756,Z1756⟩,⟨(R Z2449 u79 79),Z6028,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3415,Z6902,Z3415,Z3415⟩⟩,⟨⟨(R Z781 u32 32),Z4896,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1921 u69 69),(R (R Z5496 u91 91) u120 120),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2619,Z6326,Z2619,Z2619⟩,⟨Z3666,Z7200,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,Z7472,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1151 u24 24),(R Z5197 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2159 u46 46),(R Z5776 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z6690,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z478,Z4594,Z7852,Z478⟩,⟨Z1553,(R Z5313 u91 91),Z1553,Z1553⟩,⟨(R u100 Z2279 100),(R Z5857 u120 120),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6813,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z625,(R Z4807 u91 91),Z625,Z625⟩,⟨Z1805,(R Z5421 u91 91),Z1805,Z1805⟩,⟨Z2487,Z6091,Z2487,Z2487⟩,⟨Z3458,Z6943,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z830 1),(R Z4935 u86 86),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1956,Z5549,Z1956,Z1956⟩,⟨Z2657,Z6380,Z2657,Z2657⟩,⟨Z3715,Z7230,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,Z7278,(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R (R Z4963 u91 91) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1990 7),Z5708,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 Z2700 100),Z6444,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4194 u86 86) u91 91),Z7602,(R u7 Z309 7)⟩,⟨Z1305,(R Z5225 u86 86),Z1305,Z1305⟩,⟨Z2204,Z5800,Z2204,Z2204⟩,⟨(R u121 Z2955 121),Z6741,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R (R Z4706 u63 63) u127 127),Z519,Z519⟩,⟨(R u65 Z1695 65),(R (R Z5339 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2336,Z5918,Z2336,Z2336⟩,⟨Z3317,Z6868,Z3317,Z3317⟩⟩,⟨⟨(R Z678 u46 46),Z4861,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u100 Z1863 100),(R Z5467 u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2542 121),Z6184,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3538,Z7050,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,Z7306,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5017,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2024,(R Z5740 u120 120),Z2024,Z2024⟩,⟨Z2752,Z6588,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4311 u63 63) u127 127),Z7681,(R u1 Z398 1)⟩,⟨(R u28 Z1410 28),(R (R Z5274 u86 86) u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2237,Z5819,Z2237,Z2237⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6762,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z557,(R Z4768 u86 86),Z557,Z557⟩,⟨(R u100 Z1740 100),Z5386,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2396,Z6002,Z2396,Z2396⟩,⟨Z3359,Z6887,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4882 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1899,(R Z5484 u91 91),Z1899,Z1899⟩,⟨(R Z2586 u54 54),Z6272,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3620,Z7185,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,Z7422,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1081,Z5045,Z1081,Z1081⟩,⟨(R u121 Z2115 121),(R Z5758 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2846 u63 63),Z6658,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z456,Z4402,Z7830,Z456⟩,⟨Z1485,(R Z5301 u86 86),Z1485,Z1485⟩,⟨(R Z2267 u36 36),Z5843,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u28 Z3091 28),Z6791,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z593 u92 92),Z4793,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1765,Z5406,Z1765,Z1765⟩,⟨(R (R Z2453 u79 79) u127 127),Z6032,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3427,Z6910,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z796 96),(R (R Z4900 u63 63) u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1925,(R (R Z5500 u91 91) u120 120),Z1925,Z1925⟩,⟨Z2629,Z6336,Z2629,Z2629⟩,⟨Z3674,Z7209,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z259,(R Z3990 u91 91),Z7478,Z259⟩,⟨(R u57 Z1248 57),(R Z5202 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,(R Z5780 u120 120),Z2164,Z2164⟩,⟨(R u57 Z2938 57),Z6706,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z482,Z4614,Z482,Z482⟩,⟨(R Z1579 u63 63),(R Z5319 u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u100 Z2283 100),(R (R (R Z5861 u63 63) u120 120) u127 127),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u62 Z3183 62),Z6824,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z644,(R Z4811 u91 91),Z644,Z644⟩,⟨(R u100 Z1847 100),(R Z5425 u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2501,Z6120,Z2501,Z2501⟩,⟨Z3472,Z6967,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z847 65),Z4941,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,(R (R Z5565 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2661,Z6387,Z2661,Z2661⟩,⟨Z3722,Z7258,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7263,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4949 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1971,Z5573,Z1971,Z1971⟩,⟨Z2666,Z6400,Z2666,Z2666⟩⟩,⟨⟨Z270,Z4026,Z7488,Z270⟩,⟨(R u121 Z1271 121),(R (R Z5208 u86 86) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2183,(R (R Z5785 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u57 Z2944 57),Z6718,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z487,Z4666,Z487,Z487⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R Z5324 u91 91) u120 120),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u100 Z2288 100),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3198 126),Z6852,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4820,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u100 Z1852 100),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2506,Z6152,Z2506,Z2506⟩,⟨Z3493,Z7025,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7285,(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z4974,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6472,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4250 u63 63) u86 86) u127 127),Z7625,(R u71 Z329 71)⟩,⟨(R Z1339 u94 94),(R Z5233 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2212,(R (R Z5806 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u121 Z2960 121),Z6749,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4726 u63 63) u120 120) u127 127),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1706,Z5371,Z1706,Z1706⟩,⟨Z2347,Z5968,Z2347,Z2347⟩,⟨Z3325,Z6875,Z3325,Z3325⟩⟩,⟨⟨Z691,Z4866,Z691,Z691⟩,⟨(R u100 Z1868 100),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2551 121),Z6212,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3581,Z7158,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,Z7379,(R u65 Z67 65)⟩,⟨Z1032,Z5023,Z1032,Z1032⟩,⟨(R Z2055 u36 36),Z5745,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2769,Z6618,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z424 65),(R Z4334 u91 91),Z7687,(R u65 Z424 65)⟩,⟨Z1447,(R Z5279 u86 86),Z1447,Z1447⟩,⟨Z2243,(R (R Z5831 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u57 Z3021 57),Z6775,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z564,(R Z4775 u86 86),Z564,Z564⟩,⟨(R u100 Z1749 100),Z5393,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2425 u63 63),Z6014,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4888 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1908,(R Z5489 u91 91),Z1908,Z1908⟩,⟨Z2608,Z6298,Z2608,Z2608⟩,⟨Z3645,Z7193,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3873,Z7459,(R Z163 u36 36)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5052,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u121 Z2125 121),Z5768,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6672,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z467,Z4554,Z7839,Z467⟩,⟨(R u62 Z1507 62),(R (R (R Z5306 u63 63) u86 86) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2272,(R (R Z5849 u63 63) u127 127),Z2272,Z2272⟩,⟨(R Z3119 u92 92),Z6801,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z599,(R (R Z4798 u63 63) u127 127),Z599,Z599⟩,⟨Z1791,(R Z5412 u120 120),Z1791,Z1791⟩,⟨Z2472,Z6068,Z2472,Z2472⟩,⟨Z3443,Z6916,Z3443,Z3443⟩⟩,⟨⟨Z811,(R (R Z4922 u86 86) u91 91),Z811,Z811⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5505 u63 63) u91 91) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2645,Z6348,Z2645,Z2645⟩,⟨Z3691,Z7220,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7268,(R u1 Z15 1)⟩,⟨Z882,(R Z4955 u91 91),Z882,Z882⟩,⟨Z1975,Z5577,Z1975,Z1975⟩,⟨Z2677,Z6424,Z2677,Z2677⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4046 u63 63) u127 127),Z7561,(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1289 28),(R (R Z5215 u86 86) u91 91),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2188,Z5792,Z2188,Z2188⟩,⟨(R u57 Z2948 57),Z6727,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z491,(R Z4682 u120 120),Z491,Z491⟩,⟨(R u1 Z1666 1),Z5331,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2310,(R (R Z5871 u63 63) u127 127),Z2310,Z2310⟩,⟨(R u126 Z3204 126),Z6861,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z655,Z4849,Z655,Z655⟩,⟨(R u100 Z1856 100),(R Z5459 u91 91),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2518 57),Z6168,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7032,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z7290,(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R (R Z4978 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2013 71),(R (R Z5724 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2732,Z6480,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z338 7),Z4294,Z7631,(R u7 Z338 7)⟩,⟨(R u28 Z1346 28),(R (R Z5265 u86 86) u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2222,(R Z5811 u120 120),Z2222,Z2222⟩,⟨(R u121 Z2964 121),Z6755,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4736 u91 91),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1729,Z5376,Z1729,Z1729⟩,⟨(R u126 Z2384 126),Z5974,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,Z6879,Z3335,Z3335⟩⟩,⟨⟨(R Z702 u94 94),Z4871,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1879,(R Z5476 u91 91),Z1879,Z1879⟩,⟨Z2564,Z6227,Z2564,Z2564⟩,⟨Z3589,Z7176,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7404,(R u65 Z71 65)⟩,⟨Z1049,(R Z5033 u120 120),Z1049,Z1049⟩,⟨(R u100 Z2067 100),(R (R Z5749 u63 63) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2806 126),Z6636,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4357 u91 91) u120 120),Z7795,(R u65 Z431 65)⟩,⟨Z1455,(R (R (R Z5291 u63 63) u86 86) u127 127),Z1455,Z1455⟩,⟨Z2249,(R (R (R Z5836 u63 63) u120 120) u127 127),Z2249,Z2249⟩,⟨(R u57 Z3034 57),Z6784,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z573,(R (R Z4781 u86 86) u120 120),Z573,Z573⟩,⟨(R u100 Z1753 100),Z5397,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2429,Z6024,Z2429,Z2429⟩,⟨Z3388,Z6898,Z3388,Z3388⟩⟩,⟨⟨Z773,Z4892,Z773,Z773⟩,⟨Z1918,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1918,Z1918⟩,⟨Z2613,Z6318,Z2613,Z2613⟩,⟨Z3661,Z7197,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3877,Z7466,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1146 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z5773 u63 63) u127 127),Z2136,Z2136⟩,⟨(R (R Z2877 u87 87) u127 127),Z6684,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z473,(R Z4578 u120 120),Z7849,Z473⟩,⟨(R u62 Z1519 62),(R (R Z5310 u86 86) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u100 Z2276 100),(R Z5854 u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3124,Z6810,Z3124,Z3124⟩⟩,⟨⟨Z620,(R Z4804 u91 91),Z620,Z620⟩,⟨(R u100 Z1796 100),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2479 u64 64),Z6083,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3449,Z6939,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z825 1),(R Z4932 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1952,Z5534,Z1952,Z1952⟩,⟨Z2652,Z6370,Z2652,Z2652⟩,⟨Z3710,Z7224,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7274,(R u65 Z19 65)⟩,⟨(R u84 Z894 84),(R Z4960 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1984 7),(R Z5584 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2694,Z6436,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z304 7),Z4086,Z7573,(R u7 Z304 7)⟩,⟨(R u28 Z1299 28),(R (R Z5220 u86 86) u91 91),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R u121 Z2952 121),Z6733,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z514,Z4694,Z514,Z514⟩,⟨(R u65 Z1689 65),Z5336,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2320 u46 46),Z5894,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3302 126),Z6865,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z675 u46 46),Z4857,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u100 Z1860 100),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2535 121),Z6176,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7044,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7301,(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5012,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u71 Z2021 71),Z5736,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2744 u54 54),Z6576,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z387,Z4306,Z7673,Z387⟩,⟨(R u28 Z1397 28),(R Z5270 u86 86),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2233,(R (R (R Z5815 u63 63) u120 120) u127 127),Z2233,Z2233⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6759,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4748 u120 120),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1735 u36 36),(R (R Z5381 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2391 126),Z5984,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4875 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,(R (R (R Z5480 u63 63) u91 91) u127 127),Z1894,Z1894⟩,⟨(R Z2582 u54 54),Z6248,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3610,Z7182,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,Z7417,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u87 87),Z5042,(R (R (R Z1073 u69 69) u86 86) u87 87),(R (R (R Z1073 u69 69) u86 86) u87 87)⟩,⟨(R u57 Z2089 57),Z5755,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2826,Z6648,Z2826,Z2826⟩⟩,⟨⟨Z450,(R (R (R Z4365 u63 63) u91 91) u127 127),Z7818,Z450⟩,⟨Z1464,(R Z5298 u86 86),Z1464,Z1464⟩,⟨Z2258,(R Z5840 u120 120),Z2258,Z2258⟩,⟨(R (R Z3069 u91 91) u127 127),Z6788,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z579,Z4790,Z579,Z579⟩,⟨Z1757,(R (R Z5402 u63 63) u127 127),Z1757,Z1757⟩,⟨(R (R Z2450 u79 79) u127 127),Z6029,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3417,Z6904,Z3417,Z3417⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4897 u63 63) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1922 u69 69),(R Z5497 u91 91),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2620,Z6328,Z2620,Z2620⟩,⟨Z3670,Z7201,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3974,Z7473,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R Z5198 u86 86),Z1235,Z1235⟩,⟨Z2160,Z5777,Z2160,Z2160⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6692,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z479,Z4598,Z479,Z479⟩,⟨(R Z1574 u32 32),(R Z5316 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2280,Z5858,Z2280,Z2280⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6815,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z631,(R Z4808 u91 91),Z631,Z631⟩,⟨Z1817,(R Z5422 u91 91),Z1817,Z1817⟩,⟨Z2489,Z6092,Z2489,Z2489⟩,⟨Z3469,Z6944,Z3469,Z3469⟩⟩,⟨⟨Z833,(R (R (R Z4936 u63 63) u86 86) u127 127),Z833,Z833⟩,⟨Z1957,Z5561,Z1957,Z1957⟩,⟨Z2658,Z6382,Z2658,Z2658⟩,⟨Z3716,Z7231,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,Z7279,(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z4964 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1992 7),Z5711,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u84 Z2701 84),Z6448,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4214 u86 86),Z7603,(R u7 Z312 7)⟩,⟨Z1313,(R Z5229 u86 86),Z1313,Z1313⟩,⟨Z2206,(R (R Z5801 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u121 Z2956 121),Z6743,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z523,(R (R Z4707 u63 63) u127 127),Z523,Z523⟩,⟨(R u65 Z1698 65),Z5364,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨Z3318,Z6869,Z3318,Z3318⟩⟩,⟨⟨Z679,Z4862,Z679,Z679⟩,⟨(R u100 Z1864 100),(R Z5468 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2544 121),Z6188,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,Z7051,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,Z7340,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5018 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2030,Z5741,Z2030,Z2030⟩,⟨Z2761,Z6592,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z415 65),(R Z4313 u91 91),Z7682,(R u65 Z415 65)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5275 u86 86),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2239,(R (R Z5822 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6763,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4769 u86 86) u91 91),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1741 100),(R Z5387 u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2401,Z6004,Z2401,Z2401⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z4884,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1900,(R (R Z5485 u91 91) u120 120),Z1900,Z1900⟩,⟨Z2599,Z6276,Z2599,Z2599⟩,⟨Z3632,Z7186,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,Z7429,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5046 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2848,Z6660,Z2848,Z2848⟩⟩,⟨⟨Z458,Z4406,Z7831,Z458⟩,⟨Z1487,(R (R (R Z5302 u63 63) u86 86) u127 127),Z1487,Z1487⟩,⟨(R Z2268 u36 36),(R Z5844 u120 120),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R Z3092 u64 64),Z6792,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z595 u92 92),Z4794,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1779,(R (R Z5407 u63 63) u127 127),Z1779,Z1779⟩,⟨Z2454,Z6044,Z2454,Z2454⟩,⟨Z3428,Z6911,Z3428,Z3428⟩⟩,⟨⟨Z797,(R Z4901 u120 120),Z797,Z797⟩,⟨Z1928,(R Z5501 u91 91),Z1928,Z1928⟩,⟨Z2630,Z6338,Z2630,Z2630⟩,⟨Z3675,Z7212,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z264,Z3994,Z7481,Z264⟩,⟨(R u57 Z1250 57),(R Z5203 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,Z5781,Z2171,Z2171⟩,⟨(R u57 Z2939 57),Z6708,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z483,(R (R Z4618 u63 63) u127 127),Z483,Z483⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R Z5320 u91 91),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2284,(R (R Z5862 u63 63) u127 127),Z2284,Z2284⟩,⟨(R u62 Z3190 62),Z6827,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z4812 u63 63) u91 91) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1848 100),(R Z5426 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2502,Z6124,Z2502,Z2502⟩,⟨Z3475,Z6976,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z849 65),Z4942,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z5566,Z1963,Z1963⟩,⟨Z2662,Z6390,Z2662,Z2662⟩,⟨Z3727,Z7259,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7264,(R u1 Z12 1)⟩,⟨Z859,Z4950,Z859,Z859⟩,⟨Z1972,(R Z5574 u120 120),Z1972,Z1972⟩,⟨Z2667,Z6404,Z2667,Z2667⟩⟩,⟨⟨Z271,Z4030,Z7492,Z271⟩,⟨(R u121 Z1279 121),(R (R Z5212 u86 86) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,(R Z5786 u120 120),Z2185,Z2185⟩,⟨(R u57 Z2945 57),Z6723,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z488,(R (R Z4670 u63 63) u127 127),Z488,Z488⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5325 u91 91),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2291,(R (R Z5868 u63 63) u127 127),Z2291,Z2291⟩,⟨(R u126 Z3200 126),Z6854,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z652,Z4822,Z652,Z652⟩,⟨(R u100 Z1853 100),(R Z5454 u91 91),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2507,Z6158,Z2507,Z2507⟩,⟨Z3498,Z7027,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,Z7286,(R u65 Z33 65)⟩,⟨(R Z941 u20 20),Z4975,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2007 71),Z5721,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6473,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87),(R Z4254 u91 91),Z7627,(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5234 u63 63) u86 86) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2213,(R Z5808 u120 120),Z2213,Z2213⟩,⟨(R u121 Z2961 121),Z6750,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,(R (R Z4730 u63 63) u127 127),Z546,Z546⟩,⟨Z1712,(R (R Z5372 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u126 Z2377 126),Z5970,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3326,Z6876,Z3326,Z3326⟩⟩,⟨⟨Z696,(R (R Z4867 u63 63) u127 127),Z696,Z696⟩,⟨(R u100 Z1869 100),(R Z5473 u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2556,Z6216,Z2556,Z2556⟩,⟨Z3583,Z7168,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7393,(R u65 Z68 65)⟩,⟨Z1038,(R Z5026 u120 120),Z1038,Z1038⟩,⟨(R u100 Z2057 100),(R (R Z5746 u63 63) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2770,Z6628,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z427 65),(R Z4346 u91 91),Z7777,(R u65 Z427 65)⟩,⟨Z1449,(R Z5283 u86 86),Z1449,Z1449⟩,⟨Z2245,Z5833,Z2245,Z2245⟩,⟨(R u57 Z3022 57),Z6779,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4777 u86 86),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1750 100),(R Z5394 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2426 u63 63),Z6016,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨Z758,Z4889,Z758,Z758⟩,⟨Z1909,(R Z5490 u91 91),Z1909,Z1909⟩,⟨Z2610,Z6300,Z2610,Z2610⟩,⟨Z3647,Z7194,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3874,Z7460,(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1141 7),(R (R Z5053 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5769,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2874 u87 87) u120 120),Z6676,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z469,Z4562,Z7840,Z469⟩,⟨(R u62 Z1509 62),(R (R Z5307 u86 86) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2273 100),(R Z5850 u120 120),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3120 u92 92),Z6805,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z602,(R Z4799 u91 91),Z602,Z602⟩,⟨(R u100 Z1792 100),Z5413,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6071,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3445,Z6920,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),(R Z4926 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5506 u91 91) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2646,Z6350,Z2646,Z2646⟩,⟨Z3696,Z7221,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7270,(R u1 Z16 1)⟩,⟨(R Z886 u20 20),(R Z4956 u91 91),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1976,(R (R Z5580 u63 63) u127 127),Z1976,Z1976⟩,⟨(R (R Z2689 u20 20) u36 36),Z6428,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z4058,Z7562,(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u28 Z1290 28),(R (R Z5216 u86 86) u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2189,(R Z5793 u120 120),Z2189,Z2189⟩,⟨(R u121 Z2949 121),Z6729,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z492,(R Z4683 u120 120),Z492,Z492⟩,⟨(R u1 Z1669 1),Z5332,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2313,(R (R (R Z5872 u63 63) u120 120) u127 127),Z2313,Z2313⟩,⟨(R u126 Z3205 126),Z6862,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,Z4853,Z657,Z657⟩,⟨(R u100 Z1857 100),(R Z5460 u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2522 57),Z6172,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3506,Z7034,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,Z7294,(R u1 Z37 1)⟩,⟨(R (R Z969 u87 87) u91 91),Z5008,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u71 Z2016 71),Z5730,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2735,Z6484,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R Z4301 u120 120),Z7632,(R u7 Z339 7)⟩,⟨(R u28 Z1347 28),(R Z5266 u86 86),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2224,Z5812,Z2224,Z2224⟩,⟨Z2965,Z6756,Z2965,Z2965⟩⟩,⟨⟨Z551,Z4737,Z551,Z551⟩,⟨Z1730,Z5378,Z1730,Z1730⟩,⟨(R u126 Z2386 126),Z5976,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,Z6881,Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),Z4872,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1885,(R Z5477 u91 91),Z1885,Z1885⟩,⟨Z2570,Z6232,Z2570,Z2570⟩,⟨Z3602,Z7179,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z7406,Z88⟩,⟨Z1067,(R (R Z5035 u63 63) u127 127),Z1067,Z1067⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5750 u120 120),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u126 Z2815 126),Z6640,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z436,(R (R Z4358 u91 91) u120 120),Z7796,Z436⟩,⟨Z1458,(R Z5292 u86 86),Z1458,Z1458⟩,⟨Z2252,(R (R Z5837 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u121 Z3046 121),Z6785,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z574,(R Z4782 u86 86),Z574,Z574⟩,⟨(R u100 Z1754 100),Z5399,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2432,Z6026,Z2432,Z2432⟩,⟨Z3390,Z6899,Z3390,Z3390⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4893 u63 63) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1919 u69 69),(R Z5494 u91 91),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2614,Z6322,Z2614,Z2614⟩,⟨Z3663,Z7198,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3878,Z7468,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u7 Z1148 7),(R (R Z5193 u86 86) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z5774,Z2145,Z2145⟩,⟨Z2884,Z6686,Z2884,Z2884⟩⟩,⟨⟨Z476,Z4582,Z7850,Z476⟩,⟨(R u62 Z1520 62),(R (R (R (R Z5311 u63 63) u86 86) u120 120) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u100 Z2277 100),Z5855,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6811,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z621,(R Z4805 u91 91),Z621,Z621⟩,⟨(R u100 Z1797 100),(R (R Z5417 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6084,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3454,Z6940,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z827 1),(R Z4933 u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1953,Z5540,Z1953,Z1953⟩,⟨Z2655,Z6374,Z2655,Z2655⟩,⟨Z3712,Z7225,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7275,(R u65 Z21 65)⟩,⟨Z899,(R Z4961 u91 91),Z899,Z899⟩,⟨(R u7 Z1986 7),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u100 Z2695 100),Z6438,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z305 7),Z4114,Z7598,(R u7 Z305 7)⟩,⟨(R u28 Z1300 28),(R (R (R (R Z5221 u63 63) u86 86) u91 91) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2200,Z5798,Z2200,Z2200⟩,⟨(R u121 Z2953 121),Z6734,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z515,(R Z4698 u120 120),Z515,Z515⟩,⟨(R u65 Z1692 65),(R Z5337 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2332,Z5902,Z2332,Z2332⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6866,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4858 u63 63) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u100 Z1861 100),(R Z5464 u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2538 121),Z6178,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z7048,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3822,Z7302,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5014,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u71 Z2022 71),(R (R Z5737 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2748,Z6580,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4309 u63 63) u127 127),Z7679,(R u1 Z389 1)⟩,⟨(R u28 Z1398 28),(R Z5271 u86 86),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2234,(R (R Z5816 u63 63) u127 127),Z2234,Z2234⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6760,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z555,Z4749,Z555,Z555⟩,⟨(R Z1738 u36 36),Z5383,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u126 Z2393 126),Z5996,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z713 7),Z4879,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1897,(R Z5481 u91 91),Z1897,Z1897⟩,⟨Z2584,Z6260,Z2584,Z2584⟩,⟨Z3611,Z7183,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,Z7418,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u69 69) u86 86),Z5043,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨(R u57 Z2095 57),Z5756,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2832,Z6652,Z2832,Z2832⟩⟩,⟨⟨Z452,(R (R (R Z4366 u63 63) u91 91) u127 127),Z7819,Z452⟩,⟨Z1469,(R Z5299 u86 86),Z1469,Z1469⟩,⟨Z2261,Z5841,Z2261,Z2261⟩,⟨Z3071,Z6789,Z3071,Z3071⟩⟩,⟨⟨Z581,Z4791,Z581,Z581⟩,⟨Z1758,Z5403,Z1758,Z1758⟩,⟨(R (R Z2451 u79 79) u127 127),Z6030,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3422,Z6908,Z3422,Z3422⟩⟩,⟨⟨(R Z783 u32 32),(R Z4898 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1923 u69 69),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2623,Z6330,Z2623,Z2623⟩,⟨Z3671,Z7202,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3982 u86 86),Z7474,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5199 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u46 46),(R (R Z5778 u63 63) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z6700,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z480,Z4602,Z480,Z480⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5317 u91 91),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2281,(R (R Z5859 u63 63) u127 127),Z2281,Z2281⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6816,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,(R Z4809 u91 91),Z632,Z632⟩,⟨(R u100 Z1845 100),(R Z5423 u91 91),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2493,Z6095,Z2493,Z2493⟩,⟨Z3470,Z6945,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z843 65),(R Z4937 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1960,Z5562,Z1960,Z1960⟩,⟨Z2659,Z6383,Z2659,Z2659⟩,⟨Z3718,Z7233,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,Z7281,(R u65 Z26 65)⟩,⟨Z910,(R (R (R Z4965 u63 63) u91 91) u127 127),Z910,Z910⟩,⟨(R u7 Z1993 7),Z5713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6460,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4218 u86 86),Z7615,(R u7 Z314 7)⟩,⟨Z1322,(R Z5230 u86 86),Z1322,Z1322⟩,⟨Z2207,Z5803,Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z6744,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4711 u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u65 Z1701 65),Z5366,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2344,Z5960,Z2344,Z2344⟩,⟨Z3321,Z6870,Z3321,Z3321⟩⟩,⟨⟨Z680,Z4863,Z680,Z680⟩,⟨(R u100 Z1865 100),(R Z5469 u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2547 121),Z6198,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7064,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,Z7367,(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5019,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2044,(R (R Z5742 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2764,Z6596,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z418 65),(R Z4314 u91 91),Z7683,(R u65 Z418 65)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R (R Z5276 u63 63) u86 86) u127 127),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨Z2240,(R Z5825 u120 120),Z2240,Z2240⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6764,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4770 u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1743,Z5388,Z1743,Z1743⟩,⟨Z2402,Z6008,Z2402,Z2402⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4885,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1902,(R Z5486 u91 91),Z1902,Z1902⟩,⟨Z2602,Z6284,Z2602,Z2602⟩,⟨Z3633,Z7187,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,Z7454,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1084,(R Z5048 u120 120),Z1084,Z1084⟩,⟨(R u121 Z2119 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2850 u63 63),Z6662,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z459,Z4414,Z7833,Z459⟩,⟨(R Z1495 u94 94),(R Z5303 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2269,Z5845,Z2269,Z2269⟩,⟨Z3105,Z6793,Z3105,Z3105⟩⟩,⟨⟨(R Z596 u92 92),Z4795,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1787 u36 36),(R Z5409 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2459,Z6046,Z2459,Z2459⟩,⟨Z3437,Z6912,Z3437,Z3437⟩⟩,⟨⟨(R u96 Z800 96),(R (R (R Z4902 u63 63) u120 120) u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1931,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1931,Z1931⟩,⟨Z2632,Z6340,Z2632,Z2632⟩,⟨Z3677,Z7215,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z267,Z4010,Z7482,Z267⟩,⟨(R u57 Z1251 57),(R (R Z5205 u86 86) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2175,(R (R Z5782 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u57 Z2940 57),Z6712,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,Z4634,Z484,Z484⟩,⟨(R u96 (R u88 Z1640 88) 96),(R Z5321 u91 91),(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R u100 Z2285 100),(R Z5863 u120 120),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6828,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4816,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1849 100),(R Z5427 u91 91),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2503,Z6136,Z2503,Z2503⟩,⟨Z3481,Z6977,Z3481,Z3481⟩⟩,⟨⟨(R u65 Z851 65),Z4945,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,Z5570,Z1966,Z1966⟩,⟨Z2663,Z6392,Z2663,Z2663⟩,⟨Z3729,Z7260,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35901 ok35901)
