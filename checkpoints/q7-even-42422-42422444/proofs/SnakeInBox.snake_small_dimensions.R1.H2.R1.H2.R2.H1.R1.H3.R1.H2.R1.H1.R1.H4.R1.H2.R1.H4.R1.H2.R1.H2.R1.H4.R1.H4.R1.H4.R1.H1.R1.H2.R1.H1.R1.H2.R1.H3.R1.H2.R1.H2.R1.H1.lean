import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s42035 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 8560226073697495678984) (lf 90117)) (node (lf 2751782949) (lf 92367030534184) (lf 2751782949) (lf 2751782949)) (node (lf 58829979623499) (lf 102260621869114) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 1130484879725854732) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 94568470126724) (lf 6715371533333206204444) (lf 8781695121958818873412) (lf 94568470126724)) (node (lf 1062946280693858444) (lf 1026915279752036396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704818709) (lf 1008911878103760960) (lf 5704818709) (lf 5704818709)) (node (lf 2056437) (lf 1130514567211335702) (lf 2056437) (lf 2056437))) (node (node (lf 10805764245) (lf 8412634117704157593628) (lf 10805764245) (lf 10805764245)) (node (lf 3691307031) (lf 8855355988668131672116) (lf 3691307031) (lf 3691307031)) (node (lf 69825364451407) (lf 1053965465221333076) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 1130534359360454692) (lf 3195149) (lf 3195149))) (node (node (lf 87046201075363972919820304) (lf 7527082322370501181480) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115624206496) (lf 8855301946572114755638) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808365639) (lf 8634112177562782056544) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277119) (lf 1130534361105285182) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 774711497837576199) (lf 8191020978444014092300) (lf 1335443)) (node (lf 57727649128457) (lf 1080956277599633448) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 8855446063959214129210) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 1103490769752735756) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 774704903854850076) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 8486511174787770613804) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 112156226519116) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 1130507970409906202) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 8265105201110486532124) (lf 1269787) (lf 1269787)) (node (lf 8120705079) (lf 8634040095779488186420) (lf 8120705079) (lf 8120705079)) (node (lf 6510223393) (lf 131949449314388) (lf 6510223393) (lf 6510223393)) (node (lf 3293463) (lf 1103509463195516966) (lf 3293463) (lf 3293463))) (node (node (lf 12013887651) (lf 8412535045109425029160) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 100063611879478) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 1080989263351119972) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260747) (lf 1103496271203270726) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 819754091852234763) (lf 8781541981979301953572) (lf 10000343173)) (node (lf 1044931881915941000) (lf 7527091331768779194412) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465223) (lf 8412634137495366893632) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090855) (lf 1103472078591655956) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161191059) (lf 7527091322972686172188) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766697) (lf 7084369478396991160372) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526963769429) (lf 8412724216084984234060) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264484952) (lf 1130507970812559392) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1286173) (lf 8855446047466539712540) (lf 1286173) (lf 1286173)) (node (lf 11584834533905444192282) (lf 1008905281033994292) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6778806307) (lf 1035945570093285462) (lf 6778806307) (lf 6778806307)) (node (lf 3326247) (lf 1130531061228175402) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 7527136365566029725736) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912925767) (lf 8634085132875273601078) (lf 6912925767) (lf 6912925767)) (node (lf 66527500755045) (lf 1103464381204840456) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 1103500669920936016) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11342520453) (lf 1053947873035026439) (lf 7969876249829001691198) (lf 11342520453)) (node (lf 26941055131685) (lf 864785692495446060) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 8634040102376557953088) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507191877809) (lf 1130534358286712852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537312389) (lf 837755301054070812) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 837768494790950964) (lf 12282388643) (lf 12282388643)) (node (lf 745549) (lf 1008923970718318676) (lf 745549) (lf 745549)) (node (lf 3252619) (lf 1103475378200330276) (lf 3252619) (lf 3252619))) (node (node (lf 87971467526284) (lf 6641602578033813061672) (lf 87971467526284) (lf 87971467526284)) (node (lf 11732696719070832541726) (lf 7527109351664846848054) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 13134550210374361710628) (lf 125352782102618) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309873) (lf 1130531061630828592) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 963862685006069800) (lf 1368103) (lf 1368103)) (node (lf 5973270537) (lf 1080963974583681078) (lf 5973270537) (lf 5973270537)) (node (lf 8121032745) (lf 1130511267736879112) (lf 8121032745) (lf 8121032745)) (node (lf 3244399) (lf 1130534363923857512) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286727) (lf 3506553) (lf 5682263784414951669772) (lf 286727)) (node (lf 26940786663433) (lf 8855446054063609479208) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 102263037788218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234498250) (lf 1103469879031496716) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 918828892453707908) (lf 7895963154052764991516) (lf 8560262136579375169606) (lf 918828892453707908)) (node (lf 1958065) (lf 963864884297777196) (lf 1958065) (lf 1958065)) (node (lf 52232775721031) (lf 1026926276210622528) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 1130522263792844822) (lf 2056439) (lf 2056439))) (node (node (lf 14563942551) (lf 918820093944234012) (lf 14563942551) (lf 14563942551)) (node (lf 105015642742935) (lf 98962086985780) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424664121374) (lf 1035953265466703956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 1103486373450989606) (lf 3211535) (lf 3211535))) (node (node (lf 15100813469) (lf 8264952085320225423400) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 918834385582129206) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 1053965466160939104) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 1130514570298343492) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 864783491727163403) (lf 8560262104693537964044) (lf 1089541)) (node (lf 128104447402149) (lf 6862999537914772619308) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323595) (lf 8855473085556978401338) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574827) (lf 1130517865075179532) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 774704905868115996) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 8634103141776224976940) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002144061571270) (lf 1053954470104957004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 1130514567479771162) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 8855401011470265925660) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120606761) (lf 1008905279020679220) (lf 8120606761) (lf 8120606761)) (node (lf 123710025179297) (lf 1026938369496268886) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293467) (lf 1103478677137915946) (lf 3293467) (lf 3293467))) (node (node (lf 29140078370853) (lf 819747499211669544) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778626117) (lf 8486466144289054965814) (lf 6778626117) (lf 6778626117)) (node (lf 135805726941383) (lf 1053968765098475622) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 1103503967784779846) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 98964099989515) (lf 8560262118987189125158) (lf 11074117765)) (node (lf 10994520700901422022666) (lf 8633895976193365557292) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6375989323) (lf 105559156752448) (lf 6375989323) (lf 6375989323)) (node (lf 131957436268774) (lf 1130500273425743892) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013756563) (lf 8264961085922410414108) (lf 12013756563) (lf 12013756563)) (node (lf 1080969475564863656) (lf 819754094268170292) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15034163414) (lf 1008918474770874444) (lf 15034163414) (lf 15034163414)) (node (lf 2007277) (lf 1130512368859136032) (lf 2007277) (lf 2007277))) (node (node (lf 1946378261) (lf 8855464061865049227292) (lf 1946378261) (lf 1946378261)) (node (lf 9224227823600260169882) (lf 1026919679140855860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772459235) (lf 1080981566367072342) (lf 15772459235) (lf 15772459235)) (node (lf 3260715) (lf 1103489672657010736) (lf 3260715) (lf 3260715))) (node (node (lf 125906229469349) (lf 8265006128515753967656) (lf 125906229469349) (lf 125906229469349)) (node (lf 15436669122) (lf 8634103147273783115830) (lf 15436669122) (lf 15436669122)) (node (lf 8121032807) (lf 1130491476527284232) (lf 8121032807) (lf 8121032807)) (node (lf 3506533) (lf 1130531063778312272) (lf 3506533) (lf 3506533)))) (node (node (node (lf 352267) (lf 6040485895) (lf 8191327250706466537534) (lf 352267)) (node (lf 1351106279510458404) (lf 864785694508711980) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16107839692) (lf 1008911876090445888) (lf 16107839692) (lf 16107839692)) (node (lf 1085498367919587536) (lf 1130493676490096662) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 810733704834072708) (lf 864776896402423836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 864790090541957172) (lf 1482805) (lf 1482805)) (node (lf 794653) (lf 1080981565829988436) (lf 794653) (lf 794653)) (node (lf 3318163) (lf 1103486373316771876) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 7527046293573482151976) (lf 6375612447) (lf 6375612447)) (node (lf 12819325111) (lf 8486340043499488362550) (lf 12819325111) (lf 12819325111)) (node (lf 125909316706469) (lf 126452293746778) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178809) (lf 1130511271360757822) (lf 3178809) (lf 3178809))) (node (node (lf 10847144912192706764806) (lf 1053934678895657000) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436383241) (lf 864793389076840506) (lf 5436383241) (lf 5436383241)) (node (lf 132506789388457) (lf 1130514566271811592) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342703) (lf 8560036922513145774088) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 6272559594774731063308) (lf 548875)) (node (lf 57727112241161) (lf 8855464068462118993960) (lf 57727112241161) (lf 57727112241161)) (node (lf 13691871426) (lf 963872582892437562) (lf 13691871426) (lf 13691871426)) (node (lf 16175177963) (lf 1103473177566429196) (lf 16175177963) (lf 16175177963))) (node (node (lf 647185) (lf 8633832917002489233436) (lf 8560289168072744091736) (lf 647185)) (node (lf 1564839) (lf 963864886713696300) (lf 1564839) (lf 1564839)) (node (lf 103367511432038939215151174) (lf 1035933475465379904) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 1103512760656707606) (lf 2056419) (lf 2056419))) (node (node (lf 14563844233) (lf 1008892084881096732) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220161174) (lf 1053941275965423668) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15034212566) (lf 125352782102612) (lf 15034212566) (lf 15034212566)) (node (lf 3326223) (lf 1103490771497566246) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 8855247895680004816936) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 918834387998048310) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777123) (lf 123153759010912) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 1130522266879852612) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 92367030124555) (lf 7969849206241004863510) (lf 4630585349)) (node (lf 97318121808009) (lf 7896017206044386557996) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724033677) (lf 1053944575440011322) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 1130525561656688652) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1543675923) (lf 7527082315773431414812) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333661712) (lf 1035922480349102124) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1777753) (lf 963882476483821644) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 1130531060154433562) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957988797898440714) (lf 1026906483659063324) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 1080962874132348980) (lf 1531963) (lf 1531963)) (node (lf 123709958062240) (lf 8412724221582542372950) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277089) (lf 1130511270018580522) (lf 3277089) (lf 3277089))) (node (node (lf 88253503491431971867082756) (lf 7896044225443127574568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 1008906378532306998) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394310) (lf 1080992561483350122) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490135) (lf 1103512763877933126) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 100061598367755) (lf 8560262121186212380714) (lf 13221798021)) (node (lf 12550774955) (lf 7527109346167288709164) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 1053947873035190336) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 1130514567077117972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122323) (lf 8855256896282189807644) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 8633895980591412068404) (lf 3959873587) (lf 3959873587)) (node (lf 6107586635) (lf 1026932873280389196) (lf 6107586635) (lf 6107586635)) (node (lf 1720444884563640414) (lf 1103500666699710496) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521223397525) (lf 8855473069064303984668) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 1035926878395613236) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 1035951066443415642) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 1130514568956166192) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565637) (lf 8855301938875533361192) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436399685) (lf 8634112154473037873206) (lf 5436399685) (lf 5436399685)) (node (lf 7584161893) (lf 1130494775062216712) (lf 7584161893) (lf 7584161893)) (node (lf 3424615) (lf 1130525566756962392) (lf 3424615) (lf 3424615)))) (node (node (node (lf 42334217805837) (lf 126450683035659) (lf 7674737355146901635140) (lf 42334217805837)) (node (lf 97318390292645) (lf 8486421102795223040044) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1080969471202115648) (lf 6107619411) (lf 6107619411)) (node (lf 1085497268139327664) (lf 1103478675795738646) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10256777044238822162438) (lf 8633941003393546321948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 99517816152213) (lf 8633941016587685855284) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 125351037190228) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 1130512369127571492) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 8486276985408123666472) (lf 4228112407) (lf 4228112407)) (node (lf 4362592289) (lf 7527136373262611120182) (lf 4362592289) (lf 4362592289)) (node (lf 9003074085041039229092) (lf 131949449314394) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359035) (lf 1103496270666399806) (lf 3359035) (lf 3359035))) (node (node (lf 15503532199) (lf 8634040089182418419752) (lf 15503532199) (lf 15503532199)) (node (lf 7047159889) (lf 8633941019886220738618) (lf 7047159889) (lf 7047159889)) (node (lf 128108541542568) (lf 1130522262853320712) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457393) (lf 7305793433487435923464) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 7305577262904345001996) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 1035920281325846568) (lf 2751766537) (lf 2751766537)) (node (lf 15705137346) (lf 1080966172667232314) (lf 15705137346) (lf 15705137346)) (node (lf 16175177957) (lf 1103478675124649996) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593097067841011718) (lf 6862963500321660567580) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1450033) (lf 1053936877918961708) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1053947874377547840) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 1130493676758532122) (lf 1859763) (lf 1859763))) (node (node (lf 118757994446996) (lf 1080949679992766492) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362526773) (lf 963869282344288308) (lf 4362526773) (lf 4362526773)) (node (lf 1843297) (lf 126452293746772) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 1130517866820010022) (lf 3162391) (lf 3162391))) (node (node (lf 3422904355) (lf 819747496795750440) (lf 3422904355) (lf 3422904355)) (node (lf 13624729795) (lf 1026920777310175286) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 1035953267077333092) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457353) (lf 1103512763743715396) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 864785690750451719) (lf 8781541979780278698016) (lf 2483200005)) (node (lf 792726454291169416) (lf 810742498980167724) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062963875027697804) (lf 102263038083130) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503521126143666995278) (lf 1130485979774369812) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5570256915) (lf 8264952078723155656732) (lf 5570256915) (lf 5570256915)) (node (lf 16174686381) (lf 1053936879261270060) (lf 16174686381) (lf 16174686381)) (node (lf 6510288983) (lf 1035940071327088716) (lf 6510288983) (lf 6510288983)) (node (lf 16577781943) (lf 1130494776672829472) (lf 16577781943) (lf 16577781943))) (node (node (lf 10470252690) (lf 85769960767516) (lf 10470252690) (lf 10470252690)) (node (lf 1414164371814629418) (lf 8486511179185817124916) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 1008923972329013334) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 1103496269324222506) (lf 3211559) (lf 3211559))) (node (node (lf 125905424130211) (lf 8633913988392851816488) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878448541828) (lf 1080963973643976758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 1103458883646619656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277151) (lf 1130522267282505802) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 102260621656071) (lf 8560262124484747264048) (lf 581639)) (node (lf 129205167038635) (lf 837764096744439852) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223437) (lf 963875879414054976) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792661942320) (lf 1130525562193559572) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10182981059645083369476) (lf 837755298235498524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550840499) (lf 837768492375031860) (lf 12550840499) (lf 12550840499)) (node (lf 50033349713947) (lf 1053954471044661324) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 1130531060557086752) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 1053928082765594652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705567) (lf 1080962874669400116) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 123153758814298) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 1130522265537675312) (lf 3178801) (lf 3178801))) (node (node (lf 8412490009117514285188) (lf 8265060171711282511912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352519) (lf 8855491097756464660534) (lf 5973352519) (lf 5973352519)) (node (lf 7047258153) (lf 1130500272620437512) (lf 7047258153) (lf 7047258153)) (node (lf 3441003) (lf 1130534362850115672) (lf 3441003) (lf 3441003)))) (node (node (node (lf 95118293049477) (lf 1053968763756265479) (lf 7969930296323065118788) (lf 95118293049477)) (node (lf 792728653582860428) (lf 918828890439909420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973385299) (lf 8486511185782886891584) (lf 5973385299) (lf 5973385299)) (node (lf 811091) (lf 1103489670912180246) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 918820091528314908) (lf 14429642899) (lf 14429642899)) (node (lf 134152566636692) (lf 918833285667848244) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825498701903) (lf 8053801044) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 1103503965503078436) (lf 3227913) (lf 3227913))) (node (node (lf 53328528793629) (lf 774711503340535848) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691323553) (lf 8265006136212335362102) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 8634103170363527299168) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 1130525565012131902) (lf 3522875) (lf 3522875))) (node (node (lf 15503646887) (lf 1008898681950912552) (lf 15503646887) (lf 15503646887)) (node (lf 12101532535098593296392) (lf 918836584202731578) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 61030076604459) (lf 1130531058946473992) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 7674737322161552801800) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 8560262102494514708488) (lf 155653)) (node (lf 22542605918217) (lf 92367433187368) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 1008908577555513402) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 1130485979237498892) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112160656171140) (lf 7084306414808068325404) (lf 7969930297422576746566) (lf 112160656171140)) (node (lf 1450155) (lf 1080958476085788716) (lf 1450155) (lf 1450155)) (node (lf 12544182333624451366932) (lf 8486529200181396406336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007267) (lf 1103496267982045206) (lf 2007267) (lf 2007267))) (node (node (lf 10134659209) (lf 8486421093999130017820) (lf 10134659209) (lf 10134659209)) (node (lf 34638307581975) (lf 918833288083767348) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451359) (lf 1080987063388209236) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244301) (lf 1130496976098770982) (lf 3244301) (lf 3244301))) (node (node (lf 10625756967207516225552) (lf 810740297540993064) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953452704) (lf 864791192066850870) (lf 12953452704) (lf 12953452704)) (node (lf 61029808365607) (lf 8855473106447699329120) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309887) (lf 1103490773510832196) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 774711497837576203) (lf 8559955859918876213260) (lf 1597587)) (node (lf 7046766601) (lf 1080956278002286632) (lf 7046766601) (lf 7046766601)) (node (lf 42336231399437) (lf 1026922977675739194) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 1130512367516958732) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 8412490002516081475612) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 8855446056262632734764) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 1008918473160163404) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1103489671180615706) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 8412679153700431380508) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623145) (lf 8855401024664405458996) (lf 8120623145) (lf 8120623145)) (node (lf 53332287299617) (lf 131949851967572) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 1130531060959739942) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 8486322021404397453352) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 100064014532662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 125352782266468) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 1130517868967493702) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074084997) (lf 864790088797028363) (lf 8560262117887677497380) (lf 11074084997)) (node (lf 1400875) (lf 819749695819005996) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8486421113790339317824) (lf 6376005711) (lf 6376005711)) (node (lf 16175194347) (lf 1130494775867523092) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403111059) (lf 819740899725983772) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 7527091336166825705524) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901717) (lf 8486511192379956658252) (lf 8120901717) (lf 8120901717)) (node (lf 2056427) (lf 1103489671583268896) (lf 2056427) (lf 2056427))) (node (node (lf 18143888236565) (lf 1008892086491807772) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078634) (lf 8486529193584326639668) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181492323) (lf 1035945570495938646) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 1103512761998884906) (lf 3162411) (lf 3162411))) (node (node (lf 95119098552453) (lf 864783493069537320) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 1008906380142968886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274597) (lf 1130485978969063432) (lf 7047274597) (lf 7047274597)) (node (lf 3391845) (lf 1103503968455868496) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11275411588) (lf 1080969471201902599) (lf 7674737351848366751806) (lf 11275411588)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 8855401031261475225664) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 1130488178931875862) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12147990677) (lf 7527136358968959959068) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 7527136372163099492404) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 1026938369496236116) (lf 745501) (lf 745501)) (node (lf 3260675) (lf 1130496975964553252) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 6715389554328785485864) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 837769591886659638) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603336999258325028) (lf 1053968763756265562) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375413) (lf 1103512762401538096) (lf 3375413) (lf 3375413))) (node (node (lf 56628540153895) (lf 92365017219112) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047012361) (lf 100064014827574) (lf 7047012361) (lf 7047012361)) (node (lf 132506789404901) (lf 1103490769484300296) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260783) (lf 5460866824533992112136) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 5903624713299868942348) (lf 548871)) (node (lf 57727649128487) (lf 1008898683561574440) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385855918090) (lf 963872580879171642) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234498218) (lf 1130491476795719692) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 139275) (lf 756690505345335324) (lf 8191327257303536304202) (lf 139275)) (node (lf 1400999) (lf 8486466138791496826924) (lf 1400999) (lf 1400999)) (node (lf 52232775720983) (lf 1026926276613275712) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 1130525562327777302) (lf 2023651) (lf 2023651))) (node (node (lf 14563860617) (lf 918820094346887196) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322647) (lf 1008905279020630068) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424395685918) (lf 1053967664244621396) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244303) (lf 1130507971215212582) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454621) (lf 8412526037910170271784) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033746499) (lf 8265060179407863906358) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 1053965466563592288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 1103496271069052996) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 1053934678895296519) (lf 8560262109091584475156) (lf 872488965)) (node (lf 97318121824393) (lf 7084360466799689891884) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082829) (lf 1035930176930496570) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929871) (lf 1103500665357533196) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436088337) (lf 774704906270769180) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132547092496) (lf 1026915281094344748) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9076798002144061571222) (lf 1080976068271833164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 1130517866014703642) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 963856090218020892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120705065) (lf 1026919677798596660) (lf 8120705065) (lf 8120705065)) (node (lf 123710025113761) (lf 1080981565830021206) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 1130500274902138922) (lf 3178785) (lf 3178785))) (node (node (lf 55528357437477) (lf 819747499614322728) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778691653) (lf 8634040096878999814198) (lf 6778691653) (lf 6778691653)) (node (lf 135805726941351) (lf 1080990362460094566) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 1130525565549002822) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 837769590141796359) (lf 7969849217236121141290) (lf 13221601413)) (node (lf 10994736873683535806474) (lf 819749698234925100) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449731147) (lf 1008911876090396736) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 1130507970007253012) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 8412535038512355262492) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 8264961099116549947444) (lf 1466419) (lf 1466419)) (node (lf 6376087635) (lf 1008918475173527628) (lf 6376087635) (lf 6376087635)) (node (lf 16779215084) (lf 1130514567882424352) (lf 16779215084) (lf 16779215084))) (node (node (lf 1946378253) (lf 1026906485001322524) (lf 1946378253) (lf 1946378253)) (node (lf 1564735) (lf 1026919679543509044) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1080981566769725526) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 1130511270421233712) (lf 3309867) (lf 3309867))) (node (node (lf 125905424130181) (lf 8412580081105698816040) (lf 125905424130181) (lf 125905424130181)) (node (lf 126458200121538) (lf 8855464076158700388406) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500754985) (lf 1103472077786349576) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539301) (lf 1103512764549021776) (lf 3539301) (lf 3539301)))) (node (node (node (lf 614411) (lf 6040485899) (lf 8560262132181328658494) (lf 614411)) (node (lf 1351106279510458380) (lf 864785694911365164) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16107962577) (lf 1026926274868363328) (lf 16107962577) (lf 16107962577)) (node (lf 1085498367919587504) (lf 1103473178237517846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 8265006121918684200988) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 8265006135112823734324) (lf 3557187621) (lf 3557187621)) (node (lf 696397) (lf 117655797940308) (lf 696397) (lf 696397)) (node (lf 3350935) (lf 1130507971080994852) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 774711500521963560) (lf 2080595991) (lf 2080595991)) (node (lf 105565935583414) (lf 8633913996089433210934) (lf 105565935583414) (lf 105565935583414)) (node (lf 130307766132901) (lf 1080992560946430042) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227961) (lf 1103490773108179006) (lf 3227961) (lf 3227961))) (node (node (lf 10847144912192639614982) (lf 1080956277062533160) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047159877) (lf 8265006138411358617658) (lf 7047159877) (lf 7047159877)) (node (lf 131957033582820) (lf 1103496267042521096) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375473) (lf 7231979435594699227144) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 6493920523659648335884) (lf 286739)) (node (lf 3288670245) (lf 1026913082071089192) (lf 3288670245) (lf 3288670245)) (node (lf 128656552321218) (lf 1008908577555562554) (lf 128656552321218) (lf 128656552321218)) (node (lf 15906726117) (lf 1130494775330652172) (lf 15906726117) (lf 15906726117))) (node (node (lf 253963) (lf 8855193845887406506012) (lf 8781650096957661364312) (lf 253963)) (node (lf 1958055) (lf 1008900880974168108) (lf 1958055) (lf 1958055)) (node (lf 103367511432038939215151126) (lf 1035933475868033088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403))) (node (node (lf 14563942537) (lf 1026906483659014172) (lf 14563942537) (lf 14563942537)) (node (lf 1107986125593821334) (lf 1080962874132299828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1835231) (lf 1053968763756265556) (lf 1835231) (lf 1835231)) (node (lf 3178773) (lf 1130512369261789222) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 810740299956912168) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 963870381587464246) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 8634112179761805312100) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 1103503967650562116) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 92367432777735) (lf 7305703374689027883040) (lf 1409392645)) (node (lf 128104984289445) (lf 810742496966901804) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886822541) (lf 1053944575842664506) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833871) (lf 1103509461450686476) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812111379) (lf 810733700471226396) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333628944) (lf 1035922480751755308) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53332287348821) (lf 963882478497087564) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 1130534358689366042) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 1035913683048022044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115755) (lf 98964100300852) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709957996704) (lf 8486511197877514797142) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293473) (lf 1103490771766001706) (lf 3293473) (lf 3293473))) (node (node (lf 88255274378863047984037892) (lf 837761895707918376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358017388738) (lf 1026920777310224438) (lf 125358017388738) (lf 125358017388738)) (node (lf 9076870068535266394278) (lf 1080992561886003306) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539291) (lf 1130534361642156102) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 100063611633675) (lf 7969849220534656024624) (lf 73735)) (node (lf 15772000427) (lf 837764094731173932) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 1080969471202066496) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 1103496267847827476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 819740902141902876) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840803) (lf 8855256909476329340980) (lf 3959840803) (lf 3959840803)) (node (lf 6107521051) (lf 8634112166567665778764) (lf 6107521051) (lf 6107521051)) (node (lf 1720444884563640382) (lf 1130522264463933472) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223397517) (lf 1035913684256079900) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956063) (lf 1035926878798266420) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 1053965465221333082) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 1103496269726875696) (lf 3440941) (lf 3440941))) (node (node (lf 125906229436549) (lf 864783495485456424) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973270597) (lf 8855473083357955145782) (lf 5973270597) (lf 5973270597)) (node (lf 62129454227497) (lf 1103475376321282056) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457383) (lf 1103509466550960216) (lf 3457383) (lf 3457383)))) (node (node (node (lf 80999653353768227677749252) (lf 128649974726663) (lf 7969885260326791331908) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8633995055385167888428) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 105561170067520) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 1130500273559961622) (lf 974947) (lf 974947))) (node (node (lf 10256777044239291965446) (lf 8855301932278463594524) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134152566751396) (lf 8855301945472603127860) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690034775) (lf 126450683035732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 1130514568150859812) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 8633850937998068514856) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 864791189650931766) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003056068993060733092) (lf 131949851967578) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391803) (lf 1130517868430622782) (lf 3391803) (lf 3391803))) (node (node (lf 127005875314855) (lf 8855401018067335692328) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973352457) (lf 8855301948771138011194) (lf 5973352457) (lf 5973352457)) (node (lf 131957033582760) (lf 1103503963624030216) (lf 131957033582760) (lf 131957033582760)) (node (lf 3482023) (lf 7674728314962298044424) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 7453151215494289850380) (lf 1204357)) (node (lf 7046766629) (lf 8855491090059883266088) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 102262635184186) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 1130500272888872972) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 7084324429206577840156) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 94566053789740) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653084887) (lf 1080969471739166784) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 1130494776270176282) (lf 1728691) (lf 1728691))) (node (node (lf 118757323341960) (lf 85769960718364) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691421737) (lf 8265105214304626065460) (lf 3691421737) (lf 3691421737)) (node (lf 53332690018385) (lf 1080992560946430036) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 1103500667102363686) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 7896026211044618059816) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1035927976699134006) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 8855491123045232099428) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 1130534361507938372) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 94564040146951) (lf 7231871364596804927524) (lf 4630683653)) (node (lf 1044931881915957412) (lf 810742499382820908) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1062962225558880396) (lf 918839882737614912) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584177088541573198) (lf 1130488178797658132) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10134659219) (lf 8412526031313100505116) (lf 10134659219) (lf 10134659219)) (node (lf 12953460905) (lf 1080958476622889004) (lf 12953460905) (lf 12953460905)) (node (lf 66526963769431) (lf 1080976068271882316) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 1130496975696117792) (lf 16577650871) (lf 16577650871))) (node (node (lf 12483526811) (lf 85770363420700) (lf 12483526811) (lf 12483526811)) (node (lf 1414164371814629402) (lf 8634085131775761973300) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 1008923972731666518) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 1130517867088445482) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499043) (lf 8855274917277769089064) (lf 99517413499043) (lf 99517413499043)) (node (lf 125358017388676) (lf 100063611928630) (lf 125358017388676) (lf 125358017388676)) (node (lf 9076870067985174806694) (lf 1130480481410842632) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 1130525565817438282) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 1053944574500093959) (lf 8781623053369664536624) (lf 1122313)) (node (lf 129205167022243) (lf 837764097147093036) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965261) (lf 8265105220901695832128) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792259289136) (lf 1103509461987557396) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10537312403) (lf 837755298638151708) (lf 10537312403) (lf 10537312403)) (node (lf 12148170915) (lf 837768492777685044) (lf 12148170915) (lf 12148170915)) (node (lf 12765570287405265141786) (lf 1080976068808933452) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3187075) (lf 1130534359092019232) (lf 3187075) (lf 3187075))) (node (node (lf 87971467575444) (lf 1053928083168247836) (lf 87971467575444) (lf 87971467575444)) (node (lf 11732417495893935570974) (lf 1080962875072053300) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 57731139018789) (lf 1053967664244621402) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211569) (lf 1103503966308384816) (lf 3211569) (lf 3211569))) (node (node (lf 8412526037914533249156) (lf 8412634124301227360296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094343) (lf 1053942376416755766) (lf 7047094343) (lf 7047094343)) (node (lf 8121098345) (lf 1103486371437723656) (lf 8121098345) (lf 8121098345)) (node (lf 3457387) (lf 1103509466953613406) (lf 3457387) (lf 3457387)))) (node (node (node (lf 112710479093893) (lf 1080992560946429959) (lf 8560226106682844512324) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 963864884029325356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933397) (lf 8634085138372831739968) (lf 5704933397) (lf 5704933397)) (node (lf 811059) (lf 1130511268676403222) (lf 811059) (lf 811059))) (node (node (lf 14429905047) (lf 7896125283639350624284) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 918833286070501428) (lf 1499191) (lf 1499191)) (node (lf 69825498701855) (lf 8456454228) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260681) (lf 1130525563267301412) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293661) (lf 6715425583125804515368) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624206496) (lf 8412580088802280210486) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616135) (lf 8855464099248444571744) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162431) (lf 1103509464806129726) (lf 3162431) (lf 3162431))) (node (node (lf 1035927981128999074) (lf 1035920280117788712) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12101532535098593280008) (lf 918836584605384762) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 58830516477995) (lf 1103512759717183496) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424627) (lf 7969885227341442498568) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 8781695088973470040072) (lf 286725)) (node (lf 57727112241189) (lf 8412724196293774934056) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979607107) (lf 1026922976333430842) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962059) (lf 1103466580496564236) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112161729912964) (lf 7527028272577902870556) (lf 8560226107782356140102) (lf 112161729912964)) (node (lf 1450151) (lf 94566053740588) (lf 1450151) (lf 1450151)) (node (lf 1761367) (lf 8634103152771341254720) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 1130517865746268182) (lf 2007251) (lf 2007251))) (node (node (lf 14563860629) (lf 8633995046589074866204) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841239) (lf 918833288486420532) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364418591) (lf 123153356161108) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 1103478676869480486) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207516209168) (lf 7896017203845363302440) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1597507) (lf 864791192469504054) (lf 1597507) (lf 1597507)) (node (lf 65428391780391) (lf 1035951068054077536) (lf 65428391780391) (lf 65428391780391)) (node (lf 3326271) (lf 1130512371275055172) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1597603) (lf 810740295393411083) (lf 8781316788803793485836) (lf 1597603)) (node (lf 97318121824421) (lf 92367433433128) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 1026922978078392378) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1130514566540247052) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 8486276978811053899804) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446953) (lf 1008900882584829996) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 1026932871938080844) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 1130511268944838682) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029725442067) (lf 8486466129995403804700) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362510377) (lf 963869284357554228) (lf 4362510377) (lf 4362510377)) (node (lf 12986944728738332016672) (lf 8456699988) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244315) (lf 1103512761730449446) (lf 3244315) (lf 3244315))) (node (node (lf 8338730055520019054755) (lf 8633895973994342301736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 963870381855916086) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 8855491124144743727206) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 1103500669249847366) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 98961684070411) (lf 7969849215037097885734) (lf 13221568645)) (node (lf 58827831877675) (lf 819749696221659180) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 918839885153534016) (lf 7449747535) (lf 7449747535)) (node (lf 16175194343) (lf 1130496974890811412) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 7896026204447548293148) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 819754093865517108) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967257) (lf 8634085144969901506636) (lf 8120967257) (lf 8120967257)) (node (lf 2056379) (lf 1130511269347491872) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 1008892086894460956) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078618) (lf 8634103146174271488052) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913024035) (lf 1053959968602800214) (lf 6913024035) (lf 6913024035)) (node (lf 3195179) (lf 1130534359763107882) (lf 3195179) (lf 3195179))) (node (node (lf 125905692598437) (lf 7896071247040891846696) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 1008906380545622070) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 1130488177992351752) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424613) (lf 1130525566220091472) (lf 3424613) (lf 3424613)))) (node (node (node (lf 106507) (lf 105561169854471) (lf 7969903271426765963326) (lf 106507)) (node (lf 24741897609229) (lf 8486367059599694495788) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430988) (lf 963875881427320896) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057660081) (lf 1130491477466808342) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925125) (lf 864776895999770652) (lf 12147925125) (lf 12147925125)) (node (lf 12550824099) (lf 864790090139303988) (lf 12550824099) (lf 12550824099)) (node (lf 794709) (lf 1035945568885194836) (lf 794709) (lf 794709)) (node (lf 3285391) (lf 1103478676735262756) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 6862963506918730334248) (lf 2214846487) (lf 2214846487)) (node (lf 12953575611) (lf 837769592289312822) (lf 12953575611) (lf 12953575611)) (node (lf 1603338648727093284) (lf 1080990361923141722) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391797) (lf 1130534360165761072) (lf 3391797) (lf 3391797))) (node (node (lf 10846928731713944436742) (lf 1008898681950863400) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5973352517) (lf 7527136375461634375738) (lf 5973352517) (lf 5973352517)) (node (lf 128108608659625) (lf 1130512367248523272) (lf 128108608659625) (lf 128108608659625)) (node (lf 3285391) (lf 6125057697579801018376) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 6051198665889813790732) (lf 155659)) (node (lf 2751782921) (lf 8486529186987256873000) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 8412679170193105797178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224435015574619766954) (lf 1103472078054785036) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 139271) (lf 8264898035527627112476) (lf 8560262142076933308496) (lf 139271)) (node (lf 1564843) (lf 8855401020266358947884) (lf 1564843) (lf 1564843)) (node (lf 48934106488855) (lf 8634112159970596012096) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 1103509462121775126) (lf 2023635) (lf 2023635))) (node (node (lf 10805747849) (lf 963856087936303132) (lf 10805747849) (lf 10805747849)) (node (lf 855784546461073558) (lf 1026919677798547508) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 105785658223678075989245982) (lf 1080989262411497556) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260687) (lf 1103489671985922086) (lf 3260687) (lf 3260687))) (node (node (lf 15101075617) (lf 8486313014205142695976) (lf 15101075617) (lf 15101075617)) (node (lf 6644359235) (lf 8633995060882726027318) (lf 6644359235) (lf 6644359235)) (node (lf 108203214755541699262988326) (lf 1080987063925211232) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 1130517868833275972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 1080956277062172679) (lf 7231862349700968775702) (lf 1409359877)) (node (lf 128104984289447) (lf 7527082324569524437036) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 1035930177333149754) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 1130522263121756172) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219409) (lf 6715425576528734748700) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333661736) (lf 8634112148975479734316) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076770979996205891734) (lf 112158239785036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 1130522264061280282) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 963856090620674076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1405158271735988264) (lf 1035926877187555380) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 123709622460577) (lf 117655797973078) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211553) (lf 1103486373719425066) (lf 3211553) (lf 3211553))) (node (node (lf 55528894308389) (lf 7084387486198430908456) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 963870383869182006) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1080990362862747750) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 1103509465343000646) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 864791188308672523) (lf 8781505956480817807402) (lf 11074183301)) (node (lf 10994736881380184383498) (lf 819749698637578284) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6375989319) (lf 1026926274868314176) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913489) (lf 1103489670777962516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 8486322014807327686684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 8412535051706494795828) (lf 3691421747) (lf 3691421747)) (node (lf 6376087627) (lf 8486529206778466173004) (lf 6376087627) (lf 6376087627)) (node (lf 69826975227999) (lf 1103496268653133856) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 18143888187405) (lf 1026906485403975708) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 8634112153373526245428) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 117656200872022) (lf 15369789603) (lf 15369789603)) (node (lf 3326251) (lf 1103490772168654896) (lf 3326251) (lf 3326251))) (node (node (lf 99517413499013) (lf 8486367057400671240232) (lf 99517413499013) (lf 99517413499013)) (node (lf 15436792007) (lf 1026920778652483638) (lf 15436792007) (lf 15436792007)) (node (lf 7047274537) (lf 1130493675550572552) (lf 7047274537) (lf 7047274537)) (node (lf 3359079) (lf 1130534362313244752) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155085) (lf 126450682986507) (lf 8781623061066245931070) (lf 1155085)) (node (lf 1351104630041640972) (lf 918828887621337132) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839167571) (lf 1035933474257322048) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 1130494776001740822) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256632915856606773254) (lf 8412580074508629049372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557072917) (lf 8412580087702768582708) (lf 3557072917) (lf 3557072917)) (node (lf 696349) (lf 117656200593492) (lf 696349) (lf 696349)) (node (lf 3416479) (lf 1103489671851704356) (lf 3416479) (lf 3416479))) (node (node (lf 4228112411) (lf 774711500924616744) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 837769594302578742) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 128650914381914) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277113) (lf 1130512370872401982) (lf 3277113) (lf 3277113))) (node (node (lf 100616656707747) (lf 92367030485032) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973254153) (lf 8412580091001303466042) (lf 5973254153) (lf 5973254153)) (node (lf 1080992019110461608) (lf 1130517864806744072) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408241) (lf 7305766411889671651336) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 7010429357724455305228) (lf 548883)) (node (lf 26940786647049) (lf 1026913082473742376) (lf 26940786647049) (lf 26940786647049)) (node (lf 15705145547) (lf 1035930175722438714) (lf 15705145547) (lf 15705145547)) (node (lf 15906726093) (lf 1103475376589717516) (lf 15906726093) (lf 15906726093))) (node (node (lf 253959) (lf 756690507358601244) (lf 8781695132953935151192) (lf 253959)) (node (lf 1958079) (lf 1026915279752085548) (lf 1958079) (lf 1958079)) (node (lf 103367511405016791359471638) (lf 8855491103254022799424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 1103469879971020826) (lf 2056371) (lf 2056371))) (node (node (lf 87970997764232) (lf 1035913683047972892) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107989974220062870) (lf 98964100251700) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15034212566) (lf 1080990361923141716) (lf 15034212566) (lf 15034212566)) (node (lf 3195157) (lf 1130514568285077542) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 810740300359565352) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 100061598613558) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 8855473108646722584676) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 1130525565414785092) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 92367432777739) (lf 7969786161343779700768) (lf 2483134469)) (node (lf 128104447385737) (lf 8486313016404165951532) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062963875027697860) (lf 1080966173204283450) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438324303) (lf 1130531059214909452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812127763) (lf 7896017197248293535772) (lf 1812127763) (lf 1812127763)) (node (lf 11879686313) (lf 8855491092258906521644) (lf 11879686313) (lf 11879686313)) (node (lf 5973401685) (lf 963882478899740748) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 1103472079396962336) (lf 7986667575) (lf 7986667575))) (node (node (lf 102814874558611) (lf 1053928081825939484) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 98964502954036) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976446263456) (lf 8634085150467459645526) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195173) (lf 1130512369530224682) (lf 3195173) (lf 3195173))) (node (node (lf 95119098552483) (lf 8412553059507934543912) (lf 95119098552483) (lf 95119098552483)) (node (lf 112163408068740) (lf 1035927976699183158) (lf 112163408068740) (lf 112163408068740)) (node (lf 8781695141208057757862) (lf 128651317149802) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162463) (lf 1103496271471706186) (lf 3162463) (lf 3162463)))) (node (node (node (lf 188423) (lf 864793387331960839) (lf 8560145030894435418160) (lf 188423)) (node (lf 102815948431523) (lf 8486340038001930223660) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583965263) (lf 105561170018368) (lf 7583965263) (lf 7583965263)) (node (lf 1657386792662138960) (lf 1130517865612050452) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46732801122309) (lf 7084387479601361141788) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959840787) (lf 819754096281436212) (lf 3959840787) (lf 3959840787)) (node (lf 52232909905995) (lf 8855473095452583051340) (lf 52232909905995) (lf 52232909905995)) (node (lf 1720444884563509310) (lf 1130525562998865952) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 86322065875085) (lf 1035913684658733084) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 1053941276905127988) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772442819) (lf 1080987063388209242) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 1130517867491098672) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 864783495888109608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047012421) (lf 1035927977907241014) (lf 7047012421) (lf 7047012421)) (node (lf 8121032805) (lf 1130496974085505032) (lf 8121032805) (lf 8121032805)) (node (lf 3359083) (lf 1130531064315183192) (lf 3359083) (lf 3359083)))) (node (node (node (lf 81000833945388945089052676) (lf 8053800971) (lf 8560181070686570725444) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 8855355984270085161004) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 105561572720704) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 1103486372377247766) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279781031942) (lf 864776898415689756) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134152566751380) (lf 864790092555223092) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825498701915) (lf 128649974726740) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 1103496268921569316) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 8855211866882985787432) (lf 6375858207) (lf 6375858207)) (node (lf 4362477601) (lf 7896071254737473241142) (lf 4362477601) (lf 4362477601)) (node (lf 9003074083391570215076) (lf 8456699994) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 1103500668712976446) (lf 3440955) (lf 3440955))) (node (node (lf 15503515811) (lf 963862687287787560) (lf 15503515811) (lf 15503515811)) (node (lf 7047094281) (lf 864793391090106426) (lf 7047094281) (lf 7047094281)) (node (lf 131957033566376) (lf 1130525561388253192) (lf 131957033566376) (lf 131957033566376)) (node (lf 3539313) (lf 7969876220142187741192) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 7674512144379207122956) (lf 1335429)) (node (lf 3288670217) (lf 1053934679835361320) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 102263037837370) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 1130507969470382092) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 7527046286976412385308) (lf 2214731789) (lf 2214731789)) (node (lf 26941055115281) (lf 94566456442924) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110881943) (lf 1080969472141819968) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 1130496975293464602) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118757994446984) (lf 85770363371548) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120623157) (lf 8412679166894570913844) (lf 8120623157) (lf 8120623157)) (node (lf 53332690018337) (lf 128650914381908) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227927) (lf 1130522264866586662) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 819747497198403624) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1053942375477051446) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 1053967665586847844) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 1103492972668338246) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 94566456066055) (lf 8560036937906308562980) (lf 4630814725)) (node (lf 1044928033423917192) (lf 6863008545114027376684) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062963875027648652) (lf 918839883140268096) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13503584177088541540430) (lf 1103469879568367636) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10403094675) (lf 810733702887145500) (lf 10403094675) (lf 10403094675)) (node (lf 16174686377) (lf 1080958477025542188) (lf 16174686377) (lf 16174686377)) (node (lf 8120901719) (lf 112158239834188) (lf 8120901719) (lf 8120901719)) (node (lf 8121147497) (lf 1103478676466827296) (lf 8121147497) (lf 8121147497))) (node (node (lf 102265051635858) (lf 8412724189696705167388) (lf 102265051635858) (lf 102265051635858)) (node (lf 1414164371814563866) (lf 8855446060660679245876) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181475939) (lf 1026938370838528086) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 1130522265135022122) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 837761897721184296) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 100064014581814) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1103463281693196296) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 1130531063375659082) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2751602697) (lf 1008911876090232839) (lf 7305793463174249873470) (lf 2751602697)) (node (lf 1053944578930204834) (lf 864785692092792876) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7584096337) (lf 8412679173491640680512) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074449) (lf 1130531059751780372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147925139) (lf 8633913981795782049820) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 8264979113515059462196) (lf 12148170899) (lf 12148170899)) (node (lf 794715) (lf 112158642733132) (lf 794715) (lf 794715)) (node (lf 3195139) (lf 1103473179177041956) (lf 3195139) (lf 3195139))) (node (node (lf 87971467575436) (lf 1080949680529866780) (lf 87971467575436) (lf 87971467575436)) (node (lf 11732696719620923932702) (lf 98964503199796) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1603338648727339076) (lf 1080989262411497562) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244337) (lf 1130525564072607792) (lf 3244337) (lf 3244337))) (node (node (lf 8412526040113556504708) (lf 8633995053186144632872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436399625) (lf 1053942376819408950) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642281) (lf 1130507969201946632) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539307) (lf 1130534363252768862) (lf 3539307) (lf 3539307)))) (node (node (node (lf 112711552835717) (lf 6346436651858344083484) (lf 8191327254005001420868) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 94564040474668) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973385237) (lf 8855446067257749012544) (lf 5973385237) (lf 5973385237)) (node (lf 1666396739890462770) (lf 1103490770423824406) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782145171) (lf 918820091930968092) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309031) (lf 8412634130898297126964) (lf 4228309031) (lf 4228309031)) (node (lf 52232909938767) (lf 1026943867054456916) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 1103509463061299236) (lf 3293449) (lf 3293449))) (node (node (lf 10625612834976808796176) (lf 6862999535715749363752) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953567408) (lf 8486367065097252634678) (lf 12953567408) (lf 12953567408)) (node (lf 61029942616103) (lf 1026943868396666976) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211583) (lf 1130531062570352702) (lf 3211583) (lf 3211583))) (node (node (lf 1384489) (lf 1053934678895706152) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8633995063081749282874) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1130534357481406472) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3252619) (lf 8560181037701221892104) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 5534689831825006821388) (lf 548869)) (node (lf 3288670247) (lf 8634085125178692206632) (lf 3288670247) (lf 3288670247)) (node (lf 99739700883462732043010058) (lf 102262635135034) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 1130488178260787212) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112161730035853) (lf 756690504942682140) (lf 8191327255104513048646) (lf 112161730035853)) (node (lf 1564849) (lf 94566456393772) (lf 1564849) (lf 1564849)) (node (lf 52232775721043) (lf 8855464081656258527296) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007219) (lf 1103500666028621846) (lf 2007219) (lf 2007219))) (node (node (lf 10805764233) (lf 8855355975473992138780) (lf 10805764233) (lf 10805764233)) (node (lf 100617327796375) (lf 963869282075836468) (lf 100617327796375) (lf 100617327796375)) (node (lf 105784551419033653416149022) (lf 123153758814292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 1130500274633703462) (lf 3162383) (lf 3162383))) (node (node (lf 12953329821) (lf 810740297943646248) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 918834385179476022) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 8855491120846208843872) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 1103492972534120516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106663500726404) (lf 819747494782369803) (lf 7969876222341210996748) (lf 106663500726404)) (node (lf 92919941079177) (lf 6715425585324827770924) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 8634112156672061128762) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 1103496267310956556) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 8633850931400998748188) (lf 5435957257) (lf 5435957257)) (node (lf 62125695639569) (lf 1008900882987483180) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804116066455) (lf 1035940071327039564) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 1130512368456482842) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 8634040082585348653084) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120705077) (lf 963869284760207412) (lf 8120705077) (lf 8120705077)) (node (lf 123710025179345) (lf 1008923970718351446) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 1130534359494672422) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 8855256902879259574312) (lf 1351717) (lf 1351717)) (node (lf 5704884293) (lf 8265105215404137693238) (lf 5704884293) (lf 5704884293)) (node (lf 127008828350631) (lf 1053968764695822438) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 1130522267014070342) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 98962086723595) (lf 8191327237512327004198) (lf 10000375941)) (node (lf 58827831861283) (lf 8486322023603420708908) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 963875879145603136) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 1103478675661520916) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161207443) (lf 819740900128636956) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607913) (lf 7896026217641687826484) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101272279) (lf 8855446073854818779212) (lf 15101272279) (lf 15101272279)) (node (lf 2056429) (lf 1103490771094913056) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 8486529180390187106332) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126002723126591642) (lf 8855464075059188760628) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504023779) (lf 1053959969005453398) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 1130507971886301232) (lf 3244331) (lf 3244331))) (node (node (lf 99517145063557) (lf 864783493472190504) (lf 99517145063557) (lf 99517145063557)) (node (lf 14362927298) (lf 8486529194683838267446) (lf 14362927298) (lf 14362927298)) (node (lf 7584161895) (lf 1103469878763061256) (lf 7584161895) (lf 7584161895)) (node (lf 3457381) (lf 1103509466014089296) (lf 3457381) (lf 3457381)))) (node (node (node (lf 221195) (lf 105561169854475) (lf 7969930293024530235454) (lf 221195)) (node (lf 26941055082509) (lf 8633941012189639344172) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097868) (lf 963875881829974080) (lf 15034097868) (lf 15034097868)) (node (lf 132506789224625) (lf 1103472078725873686) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516339626117) (lf 7896071240443822080028) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 7896071253637961613364) (lf 12550824083) (lf 12550824083)) (node (lf 794701) (lf 1053959967663112276) (lf 794701) (lf 794701)) (node (lf 3293443) (lf 1130500274499485732) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 7084324435803647606824) (lf 4228128799) (lf 4228128799)) (node (lf 12953575607) (lf 8412553067204515938358) (lf 12953575607) (lf 12953575607)) (node (lf 128108474425509) (lf 126451891093594) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473717) (lf 1103489673596534846) (lf 3473717) (lf 3473717))) (node (node (lf 10847144904496058220550) (lf 1026913080728780840) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094341) (lf 864793388674187322) (lf 7047094341) (lf 7047094341)) (node (lf 132506789404841) (lf 1103492968507588616) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309935) (lf 8560027915313891016712) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 6124985642184786214924) (lf 286731)) (node (lf 7046766631) (lf 8634103139577201721384) (lf 7046766631) (lf 7046766631)) (node (lf 129206375243971) (lf 8855401027962940342330) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444022773874507946) (lf 1130493675819008012) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 253969) (lf 8412471988117571960860) (lf 8781623070961850581072) (lf 253969)) (node (lf 1958059) (lf 963864886311043116) (lf 1958059) (lf 1958059)) (node (lf 52232641372183) (lf 8855473088855513284672) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 1130531059885998102) (lf 2023603) (lf 2023603))) (node (node (lf 14563942549) (lf 85767947452444) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161190) (lf 1035926877187506228) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034212566) (lf 125352379449428) (lf 15034212566) (lf 15034212566)) (node (lf 3293455) (lf 1130511269750145062) (lf 3293455) (lf 3293455))) (node (node (lf 123158188531868) (lf 8633886966795087544360) (lf 123158188531868) (lf 123158188531868)) (node (lf 5570650179) (lf 918834387595395126) (lf 5570650179) (lf 5570650179)) (node (lf 108203214782563847118569510) (lf 1080987064327864416) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227975) (lf 1103500669115629636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 1080956277062172683) (lf 7969741119849947774998) (lf 2483101701)) (node (lf 128104447402121) (lf 810742496564248620) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323589) (lf 8855491099955487916090) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 1103503963892465676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 7084360458003596869660) (lf 1204243) (lf 1204243)) (node (lf 11216124826914660876304) (lf 8855473077860397006892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 112158642438220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 1130525562596212762) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897477251082) (lf 1008892084881145884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1405189058732671016) (lf 1053941275965472820) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123709958062288) (lf 117656200626262) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244321) (lf 1130507971483648042) (lf 3244321) (lf 3244321))) (node (node (lf 55528894341157) (lf 837761895305265192) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 963870384271835190) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 126452293894246) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424599) (lf 1130531063107223622) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 100061195714571) (lf 8191327239711350259754) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 7084387488397454164012) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449731143) (lf 1035933474257272896) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 1103490770289606676) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 8633895967397272535068) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8486322028001467220020) (lf 3959857203) (lf 3959857203)) (node (lf 6376087579) (lf 8855464088253328293964) (lf 6376087579) (lf 6376087579)) (node (lf 69826438225983) (lf 1130517866417356832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1946329101) (lf 8634112140179386712092) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956091) (lf 8855473082258443518004) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772475619) (lf 1026943867054456922) (lf 15772475619) (lf 15772475619)) (node (lf 3375405) (lf 1130512369932877872) (lf 3375405) (lf 3375405))) (node (node (lf 125906229502117) (lf 8633941009990616088616) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121538) (lf 1026920779055136822) (lf 126458200121538) (lf 126458200121538)) (node (lf 66528037642341) (lf 1103473177297993736) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408231) (lf 1103503968992739416) (lf 3408231) (lf 3408231)))) (node (node (node (lf 24740152582149) (lf 1035945568885194763) (lf 8781695118660283990078) (lf 24740152582149)) (node (lf 1351106279510409228) (lf 8412634126500250615852) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107603027) (lf 1053947873035239488) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367650955440) (lf 1130496975025029142) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10256777031044682629126) (lf 8486367050803601473564) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387137825643986964) (lf 8486367063997741006900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 630813) (lf 123151745499220) (lf 630813) (lf 630813)) (node (lf 3449251) (lf 1103490771363348516) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 8412490009113151242280) (lf 6375596059) (lf 6375596059)) (node (lf 4362592305) (lf 837769594705231926) (lf 4362592305) (lf 4362592305)) (node (lf 9003074085041039229124) (lf 128651317035098) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309881) (lf 1130514569895690302) (lf 3309881) (lf 3309881))) (node (node (lf 12282306727) (lf 8265105207707556298792) (lf 12282306727) (lf 12282306727)) (node (lf 7046995977) (lf 8486367067296275890234) (lf 7046995977) (lf 7046995977)) (node (lf 1080992019110461608) (lf 1103500665089097736) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3441009) (lf 7674701293364533772296) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 7231790286609372577804) (lf 548899)) (node (lf 57727649128485) (lf 8855473075661373751336) (lf 57727649128485) (lf 57727649128485)) (node (lf 128656552321218) (lf 1053944574500356154) (lf 128656552321218) (lf 128656552321218)) (node (lf 15906726061) (lf 1130496974353940492) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 6641602571436743295004) (lf 647199) (lf 647199)) (node (lf 1071961176731369638) (lf 1035922479141044268) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 103367511432038939215052822) (lf 1053947873974894656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1859795) (lf 1130491477735243802) (lf 1859795) (lf 1859795))) (node (node (lf 972865490509791368) (lf 1053928081825890332) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653868811560468630) (lf 98964502904884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827030) (lf 126451891093588) (lf 1827030) (lf 1827030)) (node (lf 3227925) (lf 1103496269055787046) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 7084369471799921393704) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1008906378532257846) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 1035953266674679908) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408201) (lf 1103509465208782916) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 837764092583575559) (lf 7969849211738563002400) (lf 4630618117)) (node (lf 128104984289417) (lf 8633886968994110799916) (lf 128104984289417) (lf 128104984289417)) (node (lf 936861435992506508) (lf 1080966173606936634) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291535) (lf 1130534357749841932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422773267) (lf 810733700873879580) (lf 3422773267) (lf 3422773267)) (node (lf 12953460909) (lf 1053936878858616876) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 1008918473160212556) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 1130493677161185312) (lf 16577781975) (lf 16577781975))) (node (node (lf 102265051635858) (lf 1080949679992815644) (lf 102265051635858) (lf 102265051635858)) (node (lf 32439015923739) (lf 8412724202890844700724) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709555343520) (lf 8855446079352376918102) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162407) (lf 1130514568553513002) (lf 3162407) (lf 3162407))) (node (node (lf 99517145063587) (lf 8486340035802906968104) (lf 99517145063587) (lf 99517145063587)) (node (lf 125357547602052) (lf 1053942375477100598) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076843046387410583718) (lf 131949852033136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211615) (lf 1130517869235929162) (lf 3211615) (lf 3211615)))) (node (node (node (lf 319495) (lf 918836583665713159) (lf 7969930285327948841008) (lf 319495)) (node (lf 129204227498147) (lf 8633913990591875072044) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192783) (lf 105561572671552) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662138928) (lf 1103500665894404116) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10182836931262867980292) (lf 7527109337371195686940) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 819754096684089396) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 1035940072535146572) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884026638398) (lf 1103509462792863776) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88521223348365) (lf 8855491083462813499420) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823216705591) (lf 1053941277307781172) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442787) (lf 123153356161114) (lf 15772442787) (lf 15772442787)) (node (lf 3522861) (lf 1103500667773452336) (lf 3522861) (lf 3522861))) (node (node (lf 8412526040113757855906) (lf 918826688598081576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4765294601) (lf 1035927978309894198) (lf 4765294601) (lf 4765294601)) (node (lf 66527500738601) (lf 1103478674856214536) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391851) (lf 1103512765085892696) (lf 3391851) (lf 3391851)))) (node (node (node (lf 81000834017446539126980612) (lf 123153356161035) (lf 7969903274725300846660) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 918828890037256236) (lf 97318390243469) (lf 97318390243469)) (node (lf 117661905731730) (lf 8412724209487914467392) (lf 117661905731730) (lf 117661905731730)) (node (lf 974899) (lf 1130507970141470742) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 864776898818342940) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 864790092957876276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701911) (lf 131948912263252) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211529) (lf 1103500666968145956) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 774711502937882664) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 864791190053584950) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074085041038983332) (lf 8486529217773582450784) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473723) (lf 1130522266477199422) (lf 3473723) (lf 3473723))) (node (node (lf 127005875298467) (lf 963862687690440744) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159817) (lf 864793391492759610) (lf 7047159817) (lf 7047159817)) (node (lf 1925227) (lf 1103509461182251016) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 8560172030501967134728) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 85769960259595) (lf 7969660049559096819724) (lf 1597573)) (node (lf 7046832169) (lf 1053934680238014504) (lf 7046832169) (lf 7046832169)) (node (lf 5436448843) (lf 8412724206189379584058) (lf 5436448843) (lf 5436448843)) (node (lf 15906676941) (lf 1103489670241091596) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 774704903452196892) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 8412724198492798189612) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 105561572966464) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 1130500273828397082) (lf 2007269) (lf 2007269))) (node (node (lf 118757994430600) (lf 963856088204754972) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362526761) (lf 8486466143189543338036) (lf 4362526761) (lf 4362526761)) (node (lf 53332689952801) (lf 128651317035092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 1130525563401519142) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 8264961092519480180776) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1080963973643927606) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 1080989262948466788) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244363) (lf 1130514570432561222) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 819754091852234759) (lf 8560081973902582349860) (lf 9463472261)) (node (lf 1044931881915957384) (lf 7084369473998944649260) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465227) (lf 8265060184905422045248) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538450182222) (lf 1130491477332590612) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12013707411) (lf 7084369465202851627036) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 94566456688684) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 112158642487372) (lf 6510288981) (lf 6510288981)) (node (lf 8121032793) (lf 1130500274231050272) (lf 8121032793) (lf 8121032793))) (node (node (lf 12483518610) (lf 8486511165991677591580) (lf 12483518610) (lf 12483518610)) (node (lf 1414162721943142426) (lf 1008905280631341108) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806339) (lf 1026938371241181270) (lf 6778806339) (lf 6778806339)) (node (lf 3309863) (lf 1130525563669954602) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 837761898123837480) (lf 125906229436579) (lf 125906229436579)) (node (lf 6912860231) (lf 8412724203990356328502) (lf 6912860231) (lf 6912860231)) (node (lf 62129454243941) (lf 1130484879457419272) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 1130534361910591562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061023700435124228) (lf 1008911876090232843) (lf 7674728344649111994430) (lf 9740061023700435124228)) (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 8486466149786613104704) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074417) (lf 1103512760522489876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516339626131) (lf 8855274910680699322396) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550856883) (lf 8633913994989921583156) (lf 12550856883) (lf 12550856883)) (node (lf 745557) (lf 117653784674388) (lf 745557) (lf 745557)) (node (lf 3219847) (lf 1130494776941264932) (lf 3219847) (lf 3219847))) (node (node (lf 86321998758028) (lf 85770363666460) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732696719620923899934) (lf 7084387493895012302902) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1603338648727339044) (lf 125352379449434) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260721) (lf 1103509463866605616) (lf 3260721) (lf 3260721))) (node (node (lf 8412526040113757855876) (lf 918826691014000680) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159879) (lf 1080963974181027894) (lf 7047159879) (lf 7047159879)) (node (lf 7584161833) (lf 1103489669972656136) (lf 7584161833) (lf 7584161833)) (node (lf 3162479) (lf 1103512766159634536) (lf 3162479) (lf 3162479)))) (node (node (node (lf 112711552966797) (lf 6641584557038233780252) (lf 8560262135479863541828) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 1008900880974118956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1008911877701107776) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 1130512368188047382) (lf 2023669) (lf 2023669))) (node (node (lf 117659959222418) (lf 8265060165114212745244) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309015) (lf 8486421107193269551156) (lf 4228309015) (lf 4228309015)) (node (lf 69825364451415) (lf 1035951066443415636) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 1103512761596231716) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884652048) (lf 7084360464600666636328) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953567392) (lf 8633941017687197483062) (lf 12953567392) (lf 12953567392)) (node (lf 57731273252903) (lf 1026943868799320160) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 1103512763341062206) (lf 3244351) (lf 3244351))) (node (node (lf 26940786663461) (lf 1080956277062582312) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 918836586618650682) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098538) (lf 1103463281961631756) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375481) (lf 7969930263337716285448) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p42035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448c15686ad0afe43b289fc0931d2644fc7ee914d051a145c7a28485228a443e05780b5221d453689f8fdd1d260154049836d050e0a347b28f4500d2452e89091231db645268598fcca28f0154076513f9d26015404986c5221a13fc89f806b09ae3acc09f828d015e3d148a2836d0d8a04ec04982871eca44848948edb013e054c71b514580aa1b141b582fb052203d479391438e42065c0f291418dd21cfa89fc6c50d863efc2678eb3227b04fc0118418a277062c299513985220c4a89bd10d08061b5c2fe9135902a1f5e40787d6a2670a1c1c14a298e7e0264374870e8e2f1b1489641df8312144a04ad0b31fb9024e04a912f1db6024c759816b1d261bbc54a810103fa1a54340871705ea075e0eb801d03bd1c5e36286950d023c0417b81ad146604a45144093a25e3b6c049808f0dde2a54362813b027e05440a08153003600840578e611c6e00cc03987030dc21c5c04a81fd03b23c040d680d6a25f1b140b18165225d44660cb81e4a1d744c42898fdc812b02543628291050e0a348988f271eca3d147ee81970a2e144c24290eb06d60bec0f2873d0dca1c7c88c8eb3027e02bc06180f11d2544660b580fb1d2543ae049808f06da44cc1558eb30eb2058c36d8edb0e86062c124812902462282377c6c50dde0dac1b690eb03fa0a44143828d1e4e3d947a28057032e01a488c808f05561d6436d8743049244c47ee851322663acc094816302463b6c0c588a0a2671b1409d813f0316030c76d81651d2544c6362817302de44be7498eb3225b030c09f511983fa0db48908edb22463f348598fdd221a44a404f80a51c6e37f488c912b830e0202894c2ab224f02643ac912590161c1a891c6c3015a0aac3ac86db0e0e026421f84412205448636280a905561d643af86db0dca1c1c3988099221a3f7428985190302050488d813b1d65446e0a08143028a398471b9115808e0202886c6c3089a1124881cfb321c63efa875c6ef05220a1c7938f65040e1b1434a868112ee258c4b68965063a258417a80dd01c621f409e910294f743ac36947f185223c9a378c6f10fe11bbe8869115157e1b0c55b8a7b0696446c6fe86ef12ee087488fc2871ec91bbe2de85e90bca2aec55885430d5a1b4c40888170de61bbc3f587d10caa0f742c4511ba232018c11b8f6502263b6c1c1837514d144562de8a7b09620d2c88b91150d4e1aa45598a910bc6446a88ed11900c5446e55e84c7154e11742358fcca2331b1c3488681008601142ba5115869629ec25885bd222e1b0c55c86c10ffe201c37986f10f9a1e6488c8abd0bd2178c4bc8ab30a8616242c5911b1bfa44741e89114a23b37f436386910d020fec1d28063008615d288dc3dd04123f343338f64a23316f453d84b10d82200c37787ef0ffe1bcc1a591170cae195414c845d154e446455985e512f20a94535911b1bfa0f741048fb30b423c9a88dc113070544663e686c31572150c2c483c1098e2a4288bc6a50da6429685286c0a21b1b1c34886810ae215bc88b8fe10b92176c02886c7223237f403190bf221a19ac557511980a23f8434a86910d121a041f18fb3216a0e442d9910d0336075401380dd05e9445e34886810d8e15c42b780511fc2445c4bb8063044637f288bd10d15623f8436385c7157619ac85a82311f660f8c6fe510d8d221a248864a7b8d8e1a4434486811fb229ec2b8856f1fc201441ef83f71f6637f485a8063221b07cc2d94a7b94f61b0c8868ab6a223007c01281d4a21b16f453d8fd9157e443455d85e90bc62ac435685432222205c37787d10b120f841e98dfd222b3e6c889c04500c5444655f834b0da5443653d8a9b157e16f41a586930d12443432a87eb0de61f5440886d70da613c427f8673151e17f425584d701fa443e8838eb2a21b3f641ec83e507e63ecc7cd8dfd216a01142f28062a217204440b86f30dde1fac3e88657040e162a53dd10501f63f6425e84c314f544260e48cd6a20f1b1409f510585224402881c1271d65440634a8689062543fe0c68382952b2a5426f8a80a1fb03ec18950fb8d4e172436050f98d4a1b523b2c80f0ec943de07190f38d4243ca87ac6b307821242879c2d705e91fee3fd867ca1e3062c29b47ad90261eb2877c6910d061b2a876c6d121d7195440888130fd543a600d80230769439e1a2828d068d128625284a1019943961cc8410a1c70e6420c4cd78d420bca667cccf21c616fc2e78cd6a1c7336c2e08cd4999f334466785c5199943868708fff07b63fea870cffd20020f7c7fc50df855e437639b90db90161d621a3c6c5068d4366252850e8ef7202c3bd4ffd87e20f647fe50d787921adc1e350d58fca1c7a2cec5930b3a1a72869c2d905e543463618418a19f19a41448670a19b030423b50cb8d161a5c25550c9887e1182863c023072a0e5c07482f10d39431685990b88f6b202c3da50c38a5611aa860c6c30d8a30ca85fc23100c542f611a8062a17703740dd8026a17337a426b8df4a16f1a840e48576a1630e4c85850b587220f22859c52b0a2542c62138410a15f074c0df8026a15b2004855c80f0f8542a631186caa14f1a6c34681f3062542963ff90a390262042850d0a11a0612dc69b50a189761304674509f8542196a84ec4bd098a316a5d3c4bd098a2e9a84dc3210656269a84ccc65097231fa84bc2a104d1) (q (ReplayFast.packedGroup 6 0x463675390e31d51462e02a80a5043a0264383870b0db61b8437a871d2313017c00180eca30f010c85e5169a2d202628c2c04300c5460e03982ab23031c048bfc80d0eb545f60c39150a2f745c404c516da2da02628bcc7fd0e3945de3618c9d192a18c4647517581520dd4894517386ea3b228b8c71d22df1ff4385516d8e1a45ae86a80eca2d31c3c15887618dd21d828b3c21d1b89458e8b18eaf02e6398a8b1c16b02de3a2a004c6c3055644a43ac800900aa016436d8e6f1cfe1d0c871824b0bf23a028abc06700d23a728a5c0ad014a37b28a4ce9f02d639ca89bce9d02d639ba898c1572229449602a82ed065b0cb4076911f0ed1448e3ce8408a23f202c38c510f80be026489286f48e4f1f9439350eb830e0e0a6a3c6c5048a26fc31889b6924f1b0c4b989790c6225c204ad0dd0555002e88f809500161b1c14c87a1851a09ea184c0570d8a0264894870b06da1b841b5873b05f6079204ac291061237f479380951db6249c8a740958f42002c13b8f65061237f405282751e8a3c9c0cb80571a8e01a412f86c5221e0dac1b6818d21d60252887cf2700ae1a5434482fb062607948a4883b90761cda04ad12322523f34886809486131e8400582751e8a3c9c0cb8d47061205048a88eb32262015c0838e93221e0c040b5914aa2630c240a091511d661a543448edb229e050c18981031cc1351e3d0800b04ee3d946a382071e4d351e3d0800b04ee3d9410e91311bf90c263d0800b04ee3d9489b8dfd043a1e846a38edb22b63acc8ab82fb226e37f4029800b04ea3d148b186db0e321cdc88c8f2706123a4c887916582d603b28b1d1570f42002c13b8f65226e37f40528d471db61a5434486f5229244e28adc15322a1455e3d0800b04ee3d9489b8dfd014a014c6a38edb04ea3d1412f86c506d60db41488f27043a065c15587590eba1b6c37087370df2079418091491d25454e016805ea293014c080805f005a398289bcd471db61b14349868922623c9c89b836b020e061c089818d1d263f6428983011fba12ac24588c4a26f351c76d91310d2a1a240838312a2631e84897c04921b3089c0314d478f42002c13b8f6504ea3d1489780a905223c9c0cb8d4705f645826a3c177229d249e3d0800b04ee3d9410482751e8a065c02b80a904be249a69ac3750555249e1ba82fb055643740f247f190161cda3d0c00b01270a1c046c6c7051a09f2005c28d1e8a454c1438f650126098c71b82611e02012404081531d660504049828d1e8a454c1438f6504c638dc1308f01009202040ab8e61010a01a4059808d00163a4c02a816b0fe203b438e86e10e1602643d0910d1f7e3f7421f914880170234049828d1e8a454c1438f6504c638dc1308f0100920204042800b0f423efc26b8fdd21663f3428b849d1fb20f642528fb28f431b0c871842d08563ecc7cd83d11f99002e7b282631c6e055c73080b300d21b0c0058fbf21c610ac7d98fcd00b211040ef8fdd02de04b4372c0990e4604c6406870880173d941318e3702ae3984059841b00d21b1c36189271f9a19b421f800b22623f7469a87a10dca1c9c09882451ad6061c1508c6e9a6b01a4203838b1f66062486c400b825a1c8c39386df0dca1c243d080990016101a493c41b216610c47ee8f9b221a05bc8ab408da2a60a1c7b280ad1f9a42cc7ee808d1d2644dc7b2408d89e2023c046915301260a347a280690d861a4c34480eb221e1fc4076871b0dbe1c8c095812d048a135c7df90e31f6612bc24789271a8e062427a8d348fe30c043f85157871204b420387270fca1e828a9cedb22a60a347a2914f22ae0c24793819705f63b6c897915b223e458602b820706ea07940be873710161caa8afc17d22bb0264892872aa2b7455c76d809d014638dc6fe803f0e2e02048acc10302b5455e882914ea2ab00fc03151538282454488d8eb2a2a31b1409d514f8d8a44cc1b5514d8db61bd402f514b81da44860f290ed8e3e1f9439e4aa781da017c41ec7191077202c37a46ef901a1c52049c09305220a1c79382071ec9024e049828d1e8a01a436286c30dde20ec54c8a53048e20f41b58a6105f60a441438f271eca079439d86e10e162a9c1ba8edb21da03ec54450ed9076121428b8fdd221a44dc04c4aa7a29620f61b6828d1e8a1bbc41d809300d220f41438f65224644847e68edb21663f748869137225122ae20d8406907b3a4c377829106ce3c9c1808a448ddf024c1468f4500d21bbc41e88ab06da0a4414383671e4e3d94526912322423f3476d90b31fba43b41808e9291570a347a286ef0d8a0dac53582871eca452c1ba8edb115603ec54848ab8d8a296c38b8eb3024e22ac24285171fba13cc0c48aa6a2971b14148910106d544fe40987f68ddf1bbc1b6809300d244fc7ee8291050e3c9c7b28057229545160558fcca27f01a4377836d227e024c8765137814a041c6fe50eda21a1b0c14882870e2e3c9c7b28eb300ae44a426b9123013e44dc7df4a9588561052377d13f01261bbc54a86c50d860d2c1b582fb06120a1c1468f270e2e3d947a28057032e079475980690e6e1ce439d86db0dbe1b843ac87450e16092c29e90ed1fba443426b80991f7e02b404f9137882a3f342158e36a1db3c9c02b86910d1213c428b84a51f6616ec8768375226e3b6c04c90b3015a3f32876c05714ca) (ReplayFast.packedGroup 6 0x3c5476f838b081201248d1471180d2440478c8fa31d561ba422787110e75295636286c323423692123c179024601a414891010d121a442dd87170016022c0fe86c7048e3a6c0cb86e90e6e1ce436d86df0eb21d1412585f91d522a543368eab015a19448b542478d8e048c121824704f605e4034829122021a2434885bb0016022c0fe8a8b0cda29545508ab30ca2193c8dd8f191f463f240cb86e9089e08d439c914b0dbe0c243a2812904962af63148d6895671b0c8dc807f08292a8603486c51f6e46d478a80ad0ca2065c1848d65025230a2545c6c70246090c123827b02f201a414891010d121a442dd87170016022c0fe8a95236a2a2c52a8f15032e1ba439c86df0e8a092c1248aa1237245644524aa183fa193c3148fbd1ad208d40948de9014a0c2252ac6c314a92a2e363824304f607f4361864b0cd608d44528a558bf2134c6b148a59e2a37a437480a521bd091e0bc812300d20a4434486910b761c5c04581fd00161b1c36286c3152e29545568ab3157a091c2fc86350cda2a5478a8ea90252049c18488a5015202948ac90c51d9505e609180690522440434486910b761c5c005808b03fa1b1c36286c3011a2a2c0ae8fd1238e098c04f8a9714aa2ab455e88a5048e19b409391bf1d363a5c55081790611471e0348e131c0e382c37480a902c628a28dfc6c50d862a5c52a8aad157a22942fc8463024e10547544fd18d861114228844f236a388c7d18fab082a098c289846315792a2e045800b1fa22a2c2228451089e3e8c8598faa9fa3029404f81071b752a2e046812305221a2434885bb0e2e022c0fe800b0d8e2a2c3368abd04c6388c7038e290ca20f748dc91591b752af63618aad156618a455e4a8ba2021c5c3498689216646cc1318a97156604242548ab1151613fc25e8fd0a36701a47098e071c6246cc37441238522440434486910b761c5c005808b02460a3479a8dd5089e02948df8e1700560f741f083d71e763cf479890b11e6e042470b8e9d22ae1b0c0ae8ebb028a471c4a784011265471e0b18145013201d48e2c70710161bfa8dfd1bf02460a346ea8f3507ba0f5c79d8f31238710c48e0c04b010946fe091828d1baa3cd4363808d04f6071402483dd07ae3cec79884310775048e146829122021a2434885bb0e2e002c04581fd0d8e455c7818e9d1e6a113c8ac8123237219ac11a827b1dc6064c0f387370db61d644aa8e17237b027c13382ae92ab00fc040412383fa1b1c361864f1e8208d413d8ee30326079c39d86e10e1646ec091894f0c522552091c123024e02641518a96a3771b143618c2d0c52309a8dcc6c51aca30a40938950a2b3041c8ac51b7807e01040af51b58896113c7cf47118dc204a48d846eb81321bac38851b38e7605bc37091b18e1602628d6c7fd0f1d46ae7a086bf1e7946a639f87bb0f2545ae36286c31b4a30a412282aea203015c02c8f12948f121428b46e9832e079a045c1fd0522002c7838a472202022c8b5828d1e5646b43748f550156041c75f46e9807e065c38b8e9f23521ce439f86df0dd246ac3c98f5d233a015c54a8f510a2e465c2428f4f0b0e46be1c583c2a35346a417d8107229d46b6783828d1e56065c38b8e9f0116015c0fe8dd90146029c75f8f55216608e47ae804923561b7c39c81e70af2161c7a790b5079a3d2c24f83ed1eb146ae8ce87450f3a2a547a885f909ae092c205825f2347106c0424a958d862a528b5c2911e0e291c1468f2b032e39cc880808f00ae07f48ca830122b6079474f873d016a45aa8d0c2451851465636286950d120c4c1c1836aa203291c1488f07001646b41468f2b232a44048d55195832e467402b81fd0d861c5c74f919503ce15e42c38f4f21c646847a880990bf21c2436f879d232e3d7426b840d070a0f228cac7171d3e467402b873b0dc21c2c04c91a302de465475f51ad80d246928d5ce73233a015c0fe80990e161b8439d83012353015c88c91a5851a3caa880d1a3229229ce8ad8ebe948f002c8ce82911e0e015c3628e1b051a0194795910106d6291c539809923463afc8d28e73229205cc8a88f5d234f062c28951a58e2e3a7c0b791959eba42cc8ca8f54a347058c0b28e9f0e2e39ca8d0c7171d3e05bc8cfcf5d232f129428b4a73832e019402b81fd0d861c1c384870b0db61b7c37086f50e8a1cec0f3857d0b0e3d847a790e31ea217e412582651dce08d46ec802b00bd291e88086c506d602341468f2b1c360a44783800b0d8e1b0c04e80a101363afc7aa8dd9232e291c11a866b1ec2044c2be8f590d7e36bc6d386291b55291e70d8ee704ca29cc7a78587148e0c048ccc1071ce529ce70d86c70d86438c85a8f511e9610ec2fc842314e5465e34886890b66179c0c6846aa2030a4400591971eaa3c1c1468f2b032e07f402b82fb03ca1cec370870b1c3601948ce86950d12440404c809d1d7e4664189519d8d86112c227919b9ea2438c7a751999c3601948598f5d08a2026404d81071bb1440688087171d3e05bc0b18f5d21663afa8cbcf07051a3cac0cb81fd00ae0bec0f2873b0dc21c2c70d80650142111404c91010e2e3a7c0b781631eba3afc8cac5130a2e14a42528f5907b23d3a55ec6c3155e2ad43188abca3270154015809b221d00260348263013e00228c8d0e31f5545b602a916ca31f02bc05a91071d39))) (q (ReplayFast.packedGroup 6 0x113c6ad85830c4e18c461b866d152a42c470984151e1e098c01b841b055e43168c080769fa320343804c378d8a35cc61b8245025221ce89382ae8b070a440458d5b00161b0c8718f130af63c8c43985829ab702b404f8f19152a384a2c1c00b05221b0c8718f13089e440404581fd0d8e356c15787590db6160c54c8d6b011a2a543364d5b8d86438c789826104c63b7c7098235152a37441ee8f1890e71b0c328862d1e322a540468e1304c62ae2123c00b05221c5c09184790b0205e48ab808b03fa1b1436180570afa21cc8719197048e3ef47dd825f04c2098c228816f1de6389411a80491bd2029404c870b0dc21cec88c82fb06d644ac8a748738016161c0cb8057011607f43628f9f10e6356c12587430e8a1b6c36f87590e72446417d836b06da0ab41558651013e3e8c54a8e229ab7002c2c3808b03fa1b1431986270c623f4454a808d1c462a7452d809f1ab53f4604581fd0d8e1b143368fa31ae630dc0568d5b82520c22439c00b0b0e15f47d7808b03fa1b1c362826104c63bc47118235152a19b47d1914b088a19443d08631048a30da3d0c19700ae1b143618d6b185e431409486db01321d6438582b30dc20db439d836b05f644622c0c6c31d363aa42c390e31d4d11e60bc871722ae048c2bc808b0522002c2fc84791d3615f42c38eb11d4e16041308e99046a371485a83cd1d4a127c1f68eac8b031c5c2be8eb1032e015c0fe86c50d86092c3a187450db61b7c3ac873922320bec1b5836d055a0aac31680a515721e846e24479801605e4091808b05220d2c23c871722ae17e44398f1f232e3c4c2c0857b0bf2134c36386c31fa2069c130827b153121ce22585790d8e1b0c0b784d71ade18b46b5866b0bd2356c4398f13216a3c3c1d58cf490e71b0c439838b081a1e7436f8709013202a40528eb9020e37422c1c7070e86092c126819502523b7c04c8235014a374223cc00b02f217e438b91570246022c1a585830afa11e419b826109a63f42862c7070e860264094824e9fa31b1c3618d6f0c5a35ac33585e91ada356c2af90f91f13428c3e047c39f46465c7e245859c46465c71844d9a18a372219bc57d0b0616140cb80570bf207f436386c50d86092c3a187450db61b7c3ac873922320bec1b5836d055a18b455c8d6f218209ec0e284d9066e069c6ce86f38abe1bb633e913f0f8111e6091800b0b0e15f42c1858502f2065c02b85f908961c5c8ab808b03fa1b1c36286c302de135c6b78c170c5a0cdc6b5866b0cda17a42298d6d1ab63e2405284791532092c13d81c10e8a2cbc36f831d0e72079223cc6c304c2157c3e087c30de61bb43fb87970cfa0fe423c8cf49f13015c04c87070e161b6c37087590e760acc190911882f31c5c8ab81230016022c0fe82910d8a1b0c7818e9d00ae161c79a90e3232e3e2479b8f3f089605bc26b80990e0e1c2438586db0dbe1b843ac87230f3a1cec0bc8fd103ca0bec1b5836d056618b43138d6e9fa3097c36185871e6a438c79b844b0026005c0c9812d080e3b8c0a080711c2e3f26024808082f3015c22580990e121b7c3ce87070db61d6418482af002e189c20641238e2e002c04581fd05221b0c09190e3232e05e41468f031e7e3a7479b84511df701ac7c48057232e3cfc362816f1df60264894870b06da1b841b5873b05f607a27c4c0a9014a3aec0838dd49df7465c79f84d702de01ac02b871704be21e404c80a5013e375470b8da9a2b2255243cc25f00d6015c384870b0dbe1b84391879d0e76079c0098017025a101c0a0841b00e2021c70b47a18d8e08d43d041798246465c38b800b011607f41488179048e17e45598e9b10f23c7a559c06900ae065c3748aa184962a2e39c8a55901a1d1243cc00b052207f4045812302f2091c2fc844b048601a436386c30d221a240b784d710e6358c54c85b30bce09ec0e08d6d1ad62cbc43c8327225121e636182a918de0c741b38bb6848f01a48cb86c321c61c5c7548f151f7605bc0cb8451061202a40528ecb020e37a20bcc069232e1b0c871871703fa097c130826302f2192c32882a10546091c7548f151f7605bc02b86e908a228a227dd16f0e75091e0fe86c3089617e443c84fb00ae091c43944fb83fa112c2fc887900d21b0c8d984fb0dc21cec3748f191d363b7c26b804908d631bc04087e183160e0a27dc6c30e161f8404c863f02de13ec0b485031d32354c74b8c6f0092062c040487980d238c477d8f1f1f8a012402b80850dd2106c21887391f2a1b7c1c4912282f3465c38b81fd02f2112c2fc86390fc21b8439d88791e3e21ee02b86e890f307f436386c310f619ac2f3887914aa358a43dc6c310f635ac52ac6e9048f135c74d417984c6098412f8069232e1b0c8718e251e2a3bcc7dd80570dd2012422887390e761b7c37087230e161f8431c82450d86438c38b8ea90102465c0a08fbb08a205bc04c812b015202cc76591311ca1048e38b800b011607f414886c70d221a242dd812302f2091c12f82610e222954335866d152a2a2c2fc8f9f1de6012411a80851bd210c41eb8f88951746d488086c31ac618e43f086e10e761ba474d84d31e291c46130825f00d244040fe86c30ca246ec15082a3048a32346d48d630e2218bc54a8a8b013204a42818eaf21660e0a545c06922021c2438586df0dc21e7439d86e91e26) (q (ReplayFast.packedGroup 6 0x1f84448450389b20a341a586c30a06208c167833b0ef21e3440e86d509ea258450d8a0708c613844ee4961848a133479b4503852a002c14686810d2a0bd48e391571d52112c26c828d0d021a54361800b05220bcc17a804d238e475c74d8e9d1b8a286c13180a51c0e0c242818085124f118c28948119026204487c482389b20a3436186c5131e09141488f031baa3a740529107238e04ec0578e45028200b406b8d5b10431c5440686f689b30a3414c86810d2a1a4434486c70d861b148e7829500160a448e9897912ca25b44b988231042249c31486350b7625dc4ba90e30cda475426c91d7238e1c5c1898963063a0bd44b044d9825221cc05280a909b1475e74e85f91d514756031801b008200fc883815f12d613b443e51d38522473c1038213043a3b7c8c28dd0a173081c78a4a9d840e3a6a548d0b91b89140e09485031d5d29e63618ab9153a2a4453c848f08023e7a8e8ca9b09fe2a3a8e7c299052a00228e6c107047d472e22684490245472610a8edea38f02f488351bfa37e471c70081431c0d471e0a681451c7546fe71f8e97028e382a8dccecb02ca3a028d9cebb02c6059474e87171cdd469e07680b5016238ea8a9c24b0263026409887449c1f454c7078e168dc3113c225844522ee455471246db8d863cdc8718f348613015c04c870b0dc21cec38386db0eb21b1436181970dd24464184857905f6351c1b58a1f06da18b415951a38d8610548bb841b005601d28c9c1970b0e07aa8b7c057223207a42c38f34a2d71ff439d5163814a027c6dd515384ce098c771512b8e5e1be63fe86f89cf71b0c6f490e31bc9356e02b820922a50cde2fc8f14848f1b0c225844f02473c548718f128117015404c917101e90026148800b03fa022c0918337048e002478a4479890a123c28b8f1e80131b0c8718f13089e39b402a8d5b0d8a1a543448313232a0dac1b6828d08f23c0c00480691c26026454a87071e321b6c32885838eb20aca123c2470246002c04582910d8a1b0c34a86910d120c4c8ca836b051a160c87184190b76008c1c99107225639fc73d83d707a6370c0898e88a27f02b404c512b8d86438c1b681fd0d8a0c048958f351d3a161c5da8b69024e061c466512b80ae1b1488c87370db61d6489580ad013e45dc2c38bd716d218a412282ac8b070a440919195051a1b14344869506260dac1b68057048e0cdc005808b03fa1b1c74085830602065c0f287370db61d647d7912b014a027c6f48e25046a09ec8b7512b8d8a0aac15982450c522dba7d7c6c70d221a2433585b3227e3ef23d0c8130ee11c462be85871f5d1b7e1c9843c848f048c14886c50d2a1a24123831306d5091e09182470dbe0a3473746df848e0cdc091829100161b0c34886890b06438c2dd86df051a3c0a36fc6c321c61a543448313051a464c79a4583851a3cda123c3370246022c0fe829100d246541238e811e2a01540cb830122321ce436f87450496097c13082631de644ac71242478522048c8ca8689048601a41b683370016022c0fe86c30d22438c20c85bb0046441c3d087111cda091c7898479046a113c2c18dd08e231a2434886c321c616ec34a8313048607f436387110cda114c54a90b322c645ac8d191771f56114400451a38d86464e2c3918f86022f428b5c2431cfe380c22780088e2307f4361916b1cfe161c6d28ab30e22098c701516b8d121a54189830122451e86344869506261b1c335912322d60c043d051778d86438c20a8e2308563e8a8b5c6c31e2a3c8c871864f1e2615ec6d2514b815202946e44e358d8e1b0c34886890cd616cc8a582a11b4a15f471a915b1d61452e3618c8d22ee18b464c4e8f8e8a30de8bf82ae8f431b1c36186910d1219ac2d98e8f0c9e15f46d24337986e002c2258123011607f414886c50d2a1a24189919506d60db4146914b1cde1e840048e0322b6398c19b825f04c239a4895c04922550cde2fc806b03fa0cdc55947a18016048c1489195051a452c73785f90d8a1a2434a831306d6022c36187a122a2456c0c5808d1c06144c1318e8b1572140c54c47a1811e002c0918291232a0a348a58e6f0bf230dc225806b011607f43638e6322c642cc33687a11d09452e1488123232a0a3436286890d2a0c4c1b58c370116002c36386c3229605ac180917d226e458c2fc90b30cda3aac3288bd88f4319443d0514b8522048c8ca828d0d8a1a2434a831306d60db40bb8c3700ae002c22583fd00d6022c0fe86c30602462c8b5918f1baa17e40049119176e36ec39d915b0dc2371438584d9229602628c7d195051a1b14344869506260dac1b6844b03fa1b1c361823504f645bc086918f0bf200245248e0f84c2383a8c7d18f1dc64494722516f830e25528b5c6c70d221a2433585b3224617e47a0913f8c9e15f45e951238d862f745ec862d17a130de005844b00d6048c04581fd05221b1c36286c30d2a1a24736828d1e0617e4189919506d60db412384790b0600246e88e13046a456c3358f231d36193c2698d6a8b07015405280992252464c383825f1c261b6c89886f522a6390a23cc16b02e63a6c78f91a722a1091e78186c70d861a54340827b1dbe08e41798261146e0bb40868e4282470a3409141799e2a161c7cf412382461c5c005808b03fa0a4436386c322ae05e423c8581048e3c5487191011e26) (ReplayFast.packedGroup 6 0x3cbc0348a671f0136ce38b8e7702ca0154361871500fe0a3c20a8f811ede01ac533c44b22e928de64a8db30e2e39dc02a8f470d861b1409f813b22b6008c05e81411c3a392c032809f006601cc380880d0e121d6c51b828f08320abc7c08f6f0ca2112c7b98099216605cc7bc4a378d021a5434486c70d8609f4533831105ea292418c8a369b673d1c362836d070204fc09d915b017a050470e8e4b00ca027c0199182992b1c5c6d98c950d2a1a241884db38d2a1a2418889dd86da1b0c36289dc991b19d436186c51d4232346d9836d13bb2d144ee90c09b6719d47508c8d104632561be8aa88e871d0c86d82aa95531b0c3628aa8991b19d434a8689169b07bc1874ab98ca230ba556c6c30d8a295c55c834f14cd2a8602b8e9d22ae065c550911895532d145f84823833e19d415a8822906707cc187482390663a8441186810d2a1a4434486c70d862ae41a7835714ce29241638ab5061e089411681f31d6215c455685bf15512d163618b45069a0d5c64c4b458d862f741a78b7e90671c5c36288910d2a1a2418888230d862d141618ab91492299c1a788331ced2d1634a86890622208c34086910d8e1b0c5a28b7f192a32641ab8e7706023c2c112822d0ae23df464b85cf19092d1634a86890622208c3618b45069e0d345ee4b458d2a1a2418886c31cee20cc5248b45046607147be8bc917b6173c5ec4b458d861a0434a82f315a20c9c5ed4961973a13945e048338d021a54361830106320c84785822505e62d52411c6c30d8a0ad452b419f8cea208c0cf883312c127761a88b6a92c33a8436186c512c20aec5f84961a1821a0434a86890d861b141a88b6b061e08941798adf064e30c2419c6950d121b0c362871706222dac4b08bf1064230c2411c19f0cea20cc12f87150e2e430434a86890d861b141be831117e22dac1a88f471e5e0dd413188231d8120ce0cf86750d861b147508e9f06fa0dbc5f847378d8e1c4e231866c8db30acc3258648833f19d40cf42d38d5e13dc36a419f833e3a84883819f0db23a8438b8e7700aa097c38a8f2f0e6e3c2c88c873f0f761c8438982d30ef21e3440e80af01da03c40b986af0da91cde12f87151e5e1c5c34a86890d860c4439b8f4706fa098c5bf8e1d06ea456c76047378d021a5434886c70d8608941168eeb05e615c456881af17911b660cf873713ba20cc36c49dd8cea1c5c1808e7692f33dbc2258f808e2b1b0c36289788db31c5c33a8e7700aa097c36186c51e1627747758227033608946ee825d1e8e1b3479780a504c6017c70e86f70cee2034725871501621b6418c831d192d277688386950d02069c17986750d8602f472582ed15e20c845aa48338cea0aec1be4823a2b6387239bc737033f1b0c1a58833033e0d5c1a68c9910463a74141837c90471b0c12f86c50e2e208c4bcc25d12eb0084883482385fe39ba0cfc83306961a5434486c30d8a25d41a7819f0e2e208a0cfc25f0d861b140cf497590660d2c12f86c30d8a1c4c38b819f9d3a067c19ec19104b90b4e19e834b10660cfc16982d1059e067c38b86810d2a1a2436186c506222b444b2c2f512c702f409f419f84be1b1c36186c51d3a097400e8025033a067c141828f08323a6474d8e9f1d663aa4133805703ca01ac2258e070e7e02143dd841b0e1e1e8c20483891d4a10c4755866d015a194404c83591b6520ce1a5883312c625941ac834f12ea1a5434486c312f208c411282331b8a0c3c74d8eb100a62dfc88c8bdb06fe1cfc35f87bb1d5a1c84084810f234e398a4bcc9750d2a1a24361837d16fe0c3c0f98229191a3ac42e48c9692eb097c34086950d221a2436386c31d3209841328e9f1c0e0bcc4ba830f03e608b4758857112f22d145a685c116a925e612f86c3035e0bb46428e3b22620dfa4bac6c316fe2b441bf82ed226238ea4b2c34b0d862f744b28e9904c23a7c34086950d221a2436386c3061e0bcc1168b570ae206bc6ce496586961a5434486c3061e089474f837d06de32624b1c8330d860d5c1a68c9912c60d2c1be822505fa3a6a4b1c6950d86335c5ab831d1b6920ce1a586c310660d5c1a68c9912c31b14448c37f030e04ea419c71706961c4c1a787170d2a1a2436186c510470c445db8b7f06fe04ec0c584dd17811c4e34a86890d860c445ee433d86760cf416a82d1059e1c4a3d9c71706211cde33a8ea08e271cdc33a825f1d4237743b88e1d0e2e39dc4aa81531d82059433b8e4b00aa03b438c871f10161f94389873d0db2446401c8f0b044e3baa3b8c26504c63bac1188f468e6f19d475087711d82456c70e809b0e6d1dc605187378d9a014c02f86f50dee202c40687370e2a446478586d91c3a09941318eeb044a3d1a36cc6c50cee392c06b8141027519de36286768d9b1b14015802d1c3a392c33bc0bd02aa04f233ac295050e0022281c2d106ae0cea26dc4d9051a0d2c36186c5052a002c14884db106a20cc50f824523ae3c0c6ea8f37067a441c8e3813b014a10042028771015e39140a08813005a1d3c6ad86f50dee202c40686d90e02006403a819304d9136e281829500160d2c36186750cee1abc35886a50d9a0cec3bc878d0f66136c035844b143a1364146824523ae375479f91070e2e029485980af1cde46cc0454503852a002c26c86c30a060a8431489cf05321b0c26e84e3140e)))) (q (q (ReplayFast.packedGroup 6 0x21cc383880b0eb247d479782611dd5487e8ab8e9d032e28a28c6c6c3089211348c6521d9ec216647a7521b866a304a90cc6c3089211347b79217a1c63db28c8d1911f75485679d83cd08d6199c2d952138d8a1b3c19a84cf183948462fc8c16945328a40f351ed8d86112c22791eca3d747ac04c520f901e1fe63fc867ca41b0294553470580e61c1439f51ef8d8a47bc1a683511839482e3628b7718ea0d5c5f4520980a6080c017805ea40f0cd41ad52058df21d72901c4992403149c28851ff87220f1a8fec0a304122a9a8fdcf45239e3c028fcc5f91f7547de015802d1c2619dc72151cb8d86472a8fac373056547ce17f8f6ea3e30bfc7974aa780a646243dd873f03ca004c0028aa6a313014c37e872123114436228910c89f713ec0f451ef8d8a2ef41a78b64a3db3b2c8718ec8a3d71c348f4c7e50f01479e2248098a3cb3d1c1818e72a3c727745f851e18e1e09243a5c7bb0e95477e8ef8eb2a39f06748e751df866a3d128eec19d04f9476e1418f028f2b1e1c3ca51c5a38a02628ecc04904ea06740ea48218e12026206bc82101ad475605980b11d361c5c73651d39e560cd47a351cf8d861b14138825ca34f44ac0be47038df21c0a8b3c0b501d9436e19a8248943f13cc6bf42d580d20922049c13b0f4e0b5404990da92eb287c04c40938e2e1a54344915b01260c424b2d107017a058216ac96522ce1e9c38b813b05aa1a543448311050e087477349658f4e0b540fe86810d2a1b148d3897512ca07528d3c6c5003604fa8b3c21905a94576363910585020a0c13f50db8f4e016c860c717238e045271ac8150ee7203c3b94b5780a6028c0b2817d01da2c868bc872e8f4f2d5c74f87a71c760b54590810d22cd2c865ab8e9f0f4e38ec09d82d50d863a5c71a90c11b8a04440818a9d0706398c10f83751d622c8463050c185aa2d5c10e8e9e9c6b03ec74f86950d122a746d9c291062132560208062991b1a54344830e96af0a1c09d86950d122cee142830e8e0b1eec3824b219d5a12142468ea7154316841e647a785aa1e9c192832915412b7e13b8fc89543033c3618d1d192e034c4ac818702b51e9e06786950d020bd43618b550f4e3ab42618b109047063429b47a78d860b545aa832b15e22d5c3528b2f02761a5434484b10f4e3abc550851101f6208c1884aa18d862d5c59787a709621a94294837f10470d2c2f090a521f11e9e27a84ff1676131c59046eb8dd61e9a401c6810d2a0bd219dc7bb0dcd04ee09d880306760d5c41182d50d021a5436182f506362d5a4f8c4af021212a209dc33b13ba2aa436186c517ba2edc4f88187031a04ec5e084f50a263aba4f8c9f1067504f600d803f02c204f2411c33b0d8a208c05e813d02a227c251bd15d0301287e3f2870c93e32774554834b06fd208e19d89dd15520d2c1be833b0696277455488231b8a0b5410682851d35208e086837e90070cec4ee8aa90696200c4f88e631046281e080837e93e3471c41148918c4a16ea411c6c50d861a0434a882305ea2b7a411c6c30d8a2dac18d82d490071b0c3628b6b05fe0cee19d86c310060b54340869510462b4417a91c705222a74415c2871d3d208e361880305aa0ca45ed433b8d86200c19d8b7f0d8a2244750480390460b5434086950d8a20ac7508965100520ae0fe914f050e0a444158a9d1d3d20ae14386810d2a471c883915b05ea008400d808d03a9208e340869505e6200e16a86c306460c6c5aa433b86760b5226dd1790e8d0cee361832b063e2f6a16ac6810d2a1b0c362819f1006273c16a813f017a0cec4d2831905ea263a19dc33b01d61a54344882b06210b56361819f143e1b144dc8803139e0d3c16a89fd0d8e3a84143836b1d3e0bec1468291052a3a7474d800b1542097c150826104c638d450d8e991c0e19b48c38a9509b5200e19d819f0d86200c4118ea113e2269418082911d3527c640188231d4220ae3448695067603ac89c482385aa1b0c0cf89fd0d8a04ec0c584dd140d200e19d80eb0d861b140cf89b9143e1a54344834b06ae28da3d4c80510050cee361819f0676263c34a868105ea033c3d482d490371c3c04c47a982021ea23d8cea10e2e39da19dc2e905aa1b0c362819f1372287c19d8e6322b604fc09d8021003602f471c82ed1cd207540c389cf069e024c73b433b8e2e0b540cf86c302123ab450e89e9063a12dc4d280fb13e10b5636186c5033e26e450f82d506960d3c64642d58d861b140cf89b90d021a5416a8e97238e325417a8815131e203c167877306750b5641186c3033e0b5436289b90d021a5464a914f102a203c3b987b1019e0bd4533898e8f631b0c0cf89fd143e1ea438b80fb13e213fc28b8eae8f53398c8e38e388a071ec43df881a865b203c3d442d590461b1416a836d06d603ac88242d582ca067c64a8815101e1dcc36186c5033e26e450f882b0a060cec16a82cf0659325636189fd143e287487c84f109ea13fc50389f1098e14c2411c6c3033e208c646c37f139d299e167833a90473a8438b819f104528de18889a490471b0c34a8689062226941908a1c833f067c4118675191a1c5c64a8e77146e3b040b280551e8e1b1409f813b004602f40b08db314cd30de2f3867094cf3d1c797806901521b0c20c8f6f14ce0a4c7858ab3032e15e412586490e8a192c61b4a679e8e) (q (ReplayFast.packedGroup 6 0x1a2436186c5051216ec12690b31d963b6c75c85f924f109367db8fcd0bf209327c6cebf21663d525abc8e121660a0c75d48e185063cea44cc2831e8909361de86910d121b0c362927b1e31049626786c70d861b145ab8243066a09341fe90e3024a3e3444c82851e9e237c8bb8293255601b413191030c6a09f452d48df888a0a4c88148998d86133c20c839321c63e14289824302421b1c36288df05123d3c1f491771f4601b413190b304fa3b240ae81451131237e361841521c60ff409086910d121b1488185bb088a45dc7d1806d2166118c927815d11be49d44704f8d824a133c126844107ff1b0c20c839307fe144a617c52713bb0f841eb8f90824b133c12685130d8610641c984150836438c5ab816d00ce014c04c87070e16202c3fe86ff0e3a27747c28031024a4a841428f4f07d245dc1318076824b093436184cf08320e4c8718513070a145c2428b5700ce05b402980990e0e202c4ee8f8500621c2440686dd0dfe065c94080191cfe049424e91a317fb0fcc7d349dd87ba0ffe1f083d71f22149c7c6424d96ae0cd40b684cf00ce014c91885170a26121428c9297049a3e7c8cb8e81016a03bc38c871f10161f94395874907fe0a4c7df84451f6e42cc765818306e60a147a843ff9d020d2c34a86890d8a3c5418b81970606093c5b78aa70c6a08247df82891ea109362678b5724624a5c2898519066a05b403386c30d8a112c21f83ff08062ff44ee8293254e3f3438c871f2166118c40587e51db630bc3958749050a060c12682a11ec9277636186c50a260d2c34a868913ba0a248da929b1e4e465c181831716d527761a586950d121b0c36292ab232e0c5c4ee8bf1255b06341c052ab86961b0c3628fa31e9e42cc764838125530dcc5f852978a26111c7dc523182da133c033805301321c2c3fe871d252e134c7cf919724623a02953c517090a014c917929aa54b1f0c74252a380a615e451482090422487294dcfb3232e3a4a940c16d00ce4a0294bc4cf09a64a562898fb987c20f747dc85271f6d431617e91189e1f0f847ec4b5782da133c03386c30d8a2d5c1fe90e3082a106420d802507263c3c941828b051e0974141825f252a440c7898f4f1f0a1114104803122ee431494d52958d86438c2279272a5071b0c20c839307fa1b6c1eb8f309e1f145c24286c308320e4c1c290e300a64a0c145828f0506026438587fd0f1e49cc787929d1e253c3e02983c307ae161c787528387fa4a0c36d4b5782da133c9428b57252a113c8da84450896490c8cb8fb705164914859824706063b2c8fe82831ea14a560b684cf00ce014c04c870b0ffa1c7494a828b252e3cd48cb92311cdd4a5e14592838a260f841ee9282a52b2d5c033816d00a6026438587fd0e3a133c94c8283252a4a842698f9f232e4a5c74052a180a63c4c8cb8e6d246348c428b529f80a647940798e72a53b1c1c40587590dea1b0c3628f4f04124a6c12f825d033a4824778529b85560abc1b986511d9242cc7d1529580ce05b402980990e161ff439d870710161bd41de92951e2a05e47a8820903ce001402f529580ce4a5428983e107ba3c7678e85271e314a561c5805301321c2c3fe878f25294a66033816d00a6026438587fd0f1e3cdc78192991e6a465c94b8e6ea533014c1c592958b0e291e52383c296af133c942834b0d2a1a2436186c51e8a3efc1458f27252a46d421f8403232e3f3418b8e932166277405a83031db62dac0938b56a52b3d141458f2702da019c94a8fb3232e3a4c94bc517016a0c0c242808aa52b0f841ee8fd91f9a4a4e2938512a3f71c1c40586f51e8a0a2c793920923f54a16149816d05124a149469197051e3c0c7958e6f25230824947c303154d4a36943928b888e4962942d285250e4a2628b848502da019c8cb828f1e064a047375287851e3cd2942c51307c20f7414792839e76149c79e5281816a0c0c045527f8c6230ba7cac6c31f2949f678f8fdd0d221a2436186c51f5649ee2dd92798b0e309a93bc3570c5a07a291dc263247649c293ac6c30c5218b48dd8127129d3e060058f80a4e73ecc1eb8f9aa4e300ac03b526f8a32142a931c0a524c549ae7df86910d121b14935526d84120c22935c5bb02f230b2934c2fd1e29133e36184cf24d23e5687184191f560e4c1eb8f94a4d3133c2698fbaa4cf029404d8e1aa4cb08245145263850e3d42930ce2504fa497e1319222a4bb192c159525b851e3cea92cc28f1e6d495e24280eea4ab3f742478e92a4a73cfc70b8f3b09ae2a5479b52519d263e0405a83350265493e7d98ec9236a11140a29176a49b39dc740924ba456103291cc70d0fca1ee4384880d0f3a3cbc36d8ebb1e7e3d1420386cf0836142428c851f08ce3cea8fcc6cf23f1446e76d8f8122360cd412f813300260922503cf2f1d7648e479f8f450d9e14240bd8a0718e9492674584d71d01491e7ee84d722054916749844b1d01490e36d844b1e89440e3619102a4831b0c7b68f7921c6135c7b7523f8db6135c79f523d891e03ba91dc41b082948e675d81431c8948de02980eea46b024c8ebd1d71d6510362fc840ca4670f5c7525231890a48be05a80eea45b17e42698c16a4570cd400a8017026610141275229a1c63eea913c6c30c5618bc64c51b5a36a3ecc2238fbea44b1c1c04c522386e60cd452752218132) (ReplayFast.packedGroup 6 0x1b0c6b98d6b0c62359290ac651043a27fa908cf4723f23d928fdce731eb20414724414b850a052a8fcc6c5066a1b3c60e4fa7890a014c79a84a5245e39ba7cac6c30d8a3eac79f8fdd21c60cd49088fba9e1f04940338fdd1e7e3e547118fba96432c840c14e2387161032605c6c5183a304c27b8c0a89f705b40b78f7882970a1c0a5445989f602620a5c1250d86052c22c828912f226dc90b445988b2052c092806700a6388c7bc8fb902c60a2428b89b7090a02647b6870b232e1ff473b871d2561388e0a5812500ce014c361816f05123e0404c8709101a1c8c3ce89b71eda438c7b782831e5e17e4206840b002a13bc09649b79f023c2c34886890d861b141de85870b76358c60a8d690c520a0c6b28f2f0572091454b414b88b2049434a86890d8605b40a589b70a260a2428c8e231de2438c8cb8317248a47bc787824706062ef431a8bb69e1f3f3495390b30e323b6c40592b29de3144c8da8fa32162149c7c283ed1f4d388e28983bd089e46d47e68c2fa16230ba4dbc6c3051244347ee844f089648a4927414b82da1164033805302960a2404c870b0ffa1e3c38e89b718524a840a5845902da019c02981250512026438587fd0f1e1c744db8c290e0e202c39586f50a26146428b848509e21a543449281254a42cc7119197062e39948f781829c473b240bf9209028205147788adf1c4526de2898fcd254e149c787414b824a1b1414489b702da019c02984590512026438687e50f72049436186c502960ef487191fb242a0cd460b91f91839485678e816d0512049434886890d9e143428484850a320a0c90a51fb82da019c02980990e1220343ce87450e4604948fd9103066a065c9158407025e092420d80710282097c0438e368297049434886890d8a16ec927814b0b0e30546b4833522371b3c78e414b8e1220343a2872302da049403391fb066a065c09781330492446c059825f1cc2052c8988e36a3b71b3c28683c11ad12ff6915812f09de101a22cd1db17fa116403380530a2e12141ee9230a43720343ce4bfd97fa476e2208445087e0a248814bfd82da1164092806700a61b0c28b848505120264384870b101a1ff439187450f3a1c741ee8bfd254e4a84871919725024934141929897fb145c24283dd1e264a0473f849d17f91166092806700a61b0c1ee919508b23de47b6816f21c63dbc1448f8101321c24385880d0ffa1e7438e921b070a00541f983c71eee121424f80ef1ced46563618443087e464222cc3dd024a1b14144924f08b226de78f8f270d9e307419a91da88b31b0c871806702da014c04c8709101a1e7409286c507e649ec22c8335183a46540b68067024a1c244068723136e49440848fd888b31c343f287b90e1220343ce816d024a019c22c91faa4f7019c0b6805301321c2c3fe873b070a005c1e4857905fa07aa8cac40d2329493e3628fab1f661b3c60e833505063cd290dc40d099d46563678fba88b33c74367850908b2101c14186da9e3b0a0c79f450d8d9e14324dbc4530a6604943628fdd1db647ec28f921a899f0a0c797430982da04940338015071604cc19a9258824b133c0928309014602940538fb9050e3e32184c30905220c244db81250d863db4871829312f2493a184cf1d136e133c289851709e249ec94d92ab061242cc29392af232e4652959c72b03054ac605a9236a55f1a2434984ad01f6453a184c6250012019c3618f191eaa3e8c952820921c605ac7db844b06120a3479d52ab850e4a6e93d8625136e04943618f6d249e438c4bc527b824a3e0414a84cf024a145c2898f1d136e146424280670d863c2c7b68fb921c6465c14781631ede39dc797924f080602d40cb92370e321c7c40587e50e561d240bf8127049d3c760928f1d05263e042228291249d49d626384ac9e3b114c4db84cf0a2e121409286c70d8a3c747c08445249e0a1c336800913ba465c24c828d24ea194493d816b025239b410489baa4f71114033805301321c2c3fe871d25420fcc10483091e7949d603381211e0e452473980b50602022a4eec4530d8e19b434886890d863c4c7a785bb041219444ee524f936e133c28b8485024a019c02992319eda465c73b80b502d6468e04c917101dd3c7614a89b7099e145c0928f6d09320fcc7bb49b7899e144c09283dd136e0a441f091a2936f0f7478e83bd024a133c03380530d221a2436292311f0216ec2278c290f1e1ff4385809902c604a47c68fb90012493c8598eb90b0e08244db524f8d120ef434885bb0d8e3c643368587049948c61ee84cf0a2604941f0829523473dcc2938f769f733dcc8598ec09e3b0a1478e4f91898e14da78ec125099e019c02982891f02113c1ee8c290f1e1ff4385809902c63c741438ec09e3b42cc1438f729853144c6148385071643447dc4c29889e145c242851300a60f0c1f085871e39286e32586c30d8a30cc316824c93bb285c50d86311445093636291bb1851049626786950d121b0c362834b024a028c052809b014e3e345ab8335049a0a148bb89dd21663b2c7648eb9232e0a2418b8e651db60c0c2fc8b6a93bb0d2c27886950d121b0c3628fb70f864a9478c831706060a245b585f91f99093626781250146026c0538f91014a3e345ab83350d86144c142824d152a1054767842d0a5227727c8ce292166382a126c3bd0d22))) (q (ReplayFast.packedGroup 6 0x14c36186c50a1a3c2c7978f810412161c6b18a291ad2064431485fb84ba097c439450d824a02dc18486890d220ef42dd87f900ce014c04c870d0fca1ee438587fd0f1e14347938c2923b63c7a286c125016e0c243448691077a16ec3fc806700a6026438587fd0e761c1c4058759067a1b0c362820917fa143432588730566097c8f7825d05f606440f2450d8d121a441de85bb024a1b0c2868587157a485a286c125029602dc28683bd00ce014c04c8709101a1e7493990b11f7e0e2c2fd4bfd877a1b147a2916f0b0e30541ab8d688a1b1a2434883bd0b761b1c3618f190cda3f342c38abd1ac90c2605b87f90296019c36183090a1a30645fe8f6d1e16065c9518649216a19747b483ef1ef92ff6033805301321c2440687450e460cf40a581250d8a0cd460e8133025e004c0a0824904be098c1308bfd0db3014c04c870b0ffa1cec383880b0eb21b0c104911925460d4436c4c19816e1fe403380530296143404c870b0ffa1cec383880b0eb20c2419e81250d863c647b98209032e446495182fb0c9247bc92e450d8a1a22ae1478f2e8a1b143405b87f906120cf4092806700a61a5434480990e0e202c3ac828f0db63c0c10488ab0c962776159830f23dd22ae033805301321c24406879d029604943618649254611a400b88aa8ff305b40b18fb909f50c2618487f9067a0494033805301321c2440687230e8a27747858335026604bc00981410492097c131826117fb384c7e48ede93bb1c2c3fe873b0e0e202c3ac80530d86082488c86e905f615e42bf86490c96197415991ef1ef91fe60a580b7024a1a5434486c51ee60cd4187837d23de2fa2184c12500ce014c286828f1e5e05b404c870907c60f5c4068f411e621c8c3ce865d21620c2492c85fb880e106c234450d816e496a19ec0b7029604943618f55067a14347b2829100123c1c2fd80b9051a3cac2fc820d13f917ee1488f071eca1a4434486c70d861b141de85870b76358c60a91a5048617e41228f51152e2a5413e450d852a0cf605b814b1eaa049403380531e8e05b419e8f6501321c24385870d0e1e20343fe87e50f761c8c3a2879d0e3a1ee43f385fb1e9e02e4286828b24963caa286cf471eca05b40928f070ff23d74284c50d0d9e1214284851908d6192c31e8579079917ee0a58f4702da019c029833d01321c2c3fe878f0e1220343ce80b71eaa04942fd828b1e5648441f08f0f25263d622fdcf651852491219ec14b1e8e05b4092806700a60264384880d0e461d143ce833d01720a3c79591d317f90cf60a58f4702da0494033828f23a604cc1f080b3016a47ea05bc1250d2a1a2436186c5016e1104222843f232a440c46f82950bf6438c8cb8f6f1e2a0cf494245fb888210fc3618f9f08320e4c1f48f84867b0c5c7408123866a0c0c5b240b98d86466a05bc4530296049436380b70cda02e40058009242a0f740a580b701720a44005800913ba114c363866d00ce04840298123013205bc8cf914882471c24406879d234a1b0c8718f51024a019c2fc840b08b635aa05cc45302961b1c05b866d07ba049403380530d8a048c05c828b245605b404c870b0ffa1c7419e8651245e30647ca83351f4e145a19ec0b701720a2c0338053024a0f74229814b0d8e19b4091922b02da0264384880d0f3a1d1439181210d8a477a05cc12308a6052c36380b70cda0f7409285fb067a05b40b580b909f50cf605b812308a6052c363866d07ba049403380530d861b149288f811e1648ac328924f041215e44398a2904be0cf2928c0b700ce014c04c870b0ffa1c74383880b0eb2048c229814b0d8e19b41ee81250d8a4944328922f1ae630641a782b304124a8478f5251816e04941ee845302961b1c33681230bf63c9c1f983e91fb23e6c1c883c72463121424f92811d2548ae3618f811eda3cbc32890e32461477e8818f4523be48ac60c845b080d48be32886cf1ae517ee34886891f6616ec927412388a6052c36380b70cda0f74092806700a61b0c7a38f4f1eca48bc0b6828b01323c1c38587fd0e3a1fe47ae86cf024617ea3fcc517094a121494f45fb82da019c02980990e1e1eec3f3870d0fca1ee409286cf0a12117431e41239ade189c6b940b7852a0a4c1ee80b702da05ac27d8f6d0173465c73b40b787ba114c2fd814b024a019c02986c3016e3db478590e3051e08247b78f2f0132065c38492a3101a1924391879d0c9621cc12f826304c238747758049010a020420d81410816091409740b788a60f74312814b024a019c02986c70d861b1404c8709101a1c8c09186710b7a1fe419a8c17183a04cc00980b9016e494460a85430d5a4a1e2c4927ba41e1f3a928c59925463c4a3fcc14b08a61b1c091867107ba0a3c79a859907d20f241c88f308247019c02983dd01321c24406879d0e46052c09286c30d8a19243fc83350266306400a801308b64a8c20381228ff30f743618649051e4a1c2cc83f51e8117ee312814b024a019c02986c70d861b147a38f4f02da438c1478f5105263cac8e98f07032e305c60e92a3013217ec3248c150e1219c4356880d0b7a162439187cf0266203c05c80b70ff12af655e8d62a49f194490b5245877a1a2434885bb1e8e3c1c7b28f5d0d9e161c6b452319ede17e46b5522f8d861b148e98f65182e30743148c18a4533d742478e72a42f) (q (ReplayFast.packedGroup 6 0x1f0e2fc8e6e881b0c0c076433d9db6456c71b414b9e8a161c78141259e8a3c0c73786cf06062f5a05bc05d0146026c0538ecf1c52456c755408782e205d474587171d5d01763618125010e029405380b70296499c7aa8a9524c60a540058009051a3cac2fc805d13f9052e14380b7810e029c05280a3024a052c3e180b71f1a48447ae40b7850a1f0c0928087014a026c053814b067a028c34886890d86103470e8f81152a3dbc2fc8d6f016e27f415a82bd05762a646b58c6f0c5a0ddc6b1878b0b661e342de87f5213d21e67858f810d221a2436185bb1eda161c6b1440d8d8a04943e183350d2a1a2405b840d13651f0e0928087014a029c0a580a30d861f0c7c68f471eca3cac7ae828b0d9e3c1c9228d6f1e9e02dc5018879216a35a47a5857d0c4e3d846b985e91ac20eac67d4879810e02943e18f4702963d9405380a31f1a3d743678125067a499c795828b016e280c75f86910d1216cc2f3846b08d214b42188f5907da3d2a3e1c4cf050a021c05180a716ae052c44c81250d2a1a2478e86cf016e280c206c2bb061e27ea1ffc6910d120ef42c385bb223635a219ec6910d121b0c3628f551ee63f344708335182e30742fc86311f6e305487182850b75052e1448087014a04947a387c30526323205bc05d010f04940a58087016e0cf4005829100120cdc2278247051a490c104840c867b0a5405b43099ea211247ae40b7810e052c09286c30d8a0c241ff910d066e0cf405b8335182e307431a8fdd21660e0476d837317d102de04383ff221a02dc36189791f023de4871844f1de10ffe14988790612021c04b805307fe2ff490c8f0b1ef23db41048517094a121473b80b5246e1c6438f880b0fca1bd439e805f0dd200c42bc89dc97fb04940a58a47991a1f0e1be89fa87ff1f0c43c8309010e111c22683ff1ef23dbc617851287ff021c2268447016e052c0928335148e0ffc94b4a4784861b1c3628fbb152a09f4718826314a51f0e1848087016e049434a86890d861b147b98293066a3c645238fa321c63edc22492a50f860c0c18b8b64948f021c05b8447089a3edc1ff8fc490f30a4c0a58f47016e3d5404381250d2a1a2443c8f4f017211247ae90b3232e0e0418b89fba3de482a43cc087016e052c223844d1ea20ffc7ae4309810e02dc0a581250d2a1a243618309221a0cdc19e8509089e112c921828b0a1a42cc778838123da438c8cb83171ede1e761b9920a8a1b1b0c8c845098d2a1a247c08f451fba0a2c85983811db60dcc187920a867b021c88680b70d863f347e2844f08963bc48718fb6866f46747b24309810e0a3c79783090db60ff422492851e7d0c26941928a810f052c092833d010e0c24005829100120cdc10e840d80a6016c34886890d861b144d98a0313fa18c412285f90c5227ec45290e30b750cde0a5808706120a44004800b067a0494033812100a61a4434486c3051a3c0c1048a0313fa18c431489fb0b760ef436d8efb226e026443c887286130a54043c33d016e049403380530d861fe4184828b01321c2440687230e8a1e7419b8509148e14347c08f6d21c63dbc2fc840d0816005400b841b025a092c0a0825f04c6021c70e450d8ff2019c36186c5066a305c099812f002602cc05a81410492097c131826122ee143492691f90bf23e548cb8f9e948f142419b80b70ff2019c029833d01321c24406879d0e0e202c37f81250d86291c7b98f811c463dbc54a923b1c39291e2848337016e1fe40338053067a0c2414580990e161ff43c78709101a1e743a28723024a1b0c3628335182e3074099812f002a004c05981410492097c13182610a1a47e43188a471e1d14367308e371e0201340404509866e02dc3fc806700a60cf40a5830905160264383880b0eb204947a28f2f0d860df41b7821d18de31d431482b2866f0a4c184c0b70ff20cf4092806700a61b0c18480990e0e1c24385880b101a1ff437a87230e8a1e7439d850d0a120cdc7b68f0b1f02438c1048f6f0dd210342bc838913bb42d47b44337824a02dc3fc80670d861b1419a8c170266004c124826322ee277419b8f2693bb02dc3fc8067024a0cd4099800300a6082402f45098a1a02dc3fc806700a6026438687e50f721c24406879d067a049436185091ee63db47858f2f21c608247b789dd216a3da41c4840707da106c1e68f7708ce121424c85190a0e3de24eec0990e1220343ce86c30d8a15e45148191002e0974203825f083621cc32584688a13143405b87f900ce014c18480990e1e1eec3f3870d0fca1ee438587fd0e3a04944ee8f271e264a8478c85091e3d277628680b70ff2019c029830901321c1c4058759067a052c09286c30d8a082460c8bfd0af230a44ee8f851ade189c439825f0792009412e4f858d861b14318862d182e0d3c15949dd84121c1c40587590d2a1a24361929d1f561b3c6b7862713b930a67d990b51f360fb41e692311fb13066184814b052d2ff604c870710161d6436186c508b228a417d819123de097412f82aa8a1b02dc3fc806700a60c2404c870b0ffa1cec384880d0e8a1c8c19e83bd0a1a2ff419a8f0b1f0208242c386e897fb1a2434885bb024a019c36186c5182e3074099812f182a004c05981410c620924730927304be098c0278abd810238da286c68906121a441de85bb016e1fe419e812500ce) (ReplayFast.packedGroup 6 0x14c7308fb3005a017c0778221090a3f842d083ca81730c2405b84cf00ba11e438b9151017205c40b3808703be399205cc4cf016e0c2423c8a730e2e0cdc77880b8866f02dc267830908f21c5c34a8689062e017404985fb0486103419b84490896100c21f85091f99103638a825f00d61b1409f80af22a20504539871700a60264383870b10161ff437f86f50e3a226420687c323ee01cc709805f04ea47223e1c06b00a6026438587fd0e761c1c40587590dfe097c02e809304120abc894862723de28a40f48401000a064c18180771cd209d4701440d80a639cc2068f068bf71b1409f80af00461c5c5ab8c2e88f3017475989dd1d3e3aa47538e9b00d6112c23c8171010e465c73144798412029402e809300a61b0c36280990e0e1c2c40587fd0dea1cec23c8e63060611640f28627032217ea23cc209014a017423c80bb1ab638ea23cc05d00a6482402f8e99005200c40ce802707223a92184c0b7099e017404983090516277438b8a730fea27741de91b508f24a54362813f015e1c5c02e809300a601ac36c80990e161ff438e92570a2d11e64ee86c5027e02bc38b83bd236a0174049805308f201ac04c870b0ffa1c7436c87c30bf2495407747c380a648f479f46d98f863a4a23cc0531e6e3a047dd8069091e468a19ecf511e5617e47b24309877a02dc26783090e2e3ab426780b706121a2438b83bd0d2630a405b84cf06121c5c53986c5027e02bc1de91b500a621bc04c870b0ffa1c7423c80b7099e0c2438b886f0d8a04fc05786950d120c5c53983bd236a0cf436c871504be2a62437c6930d120ef425786910b7601ac7df8e811f7605e4247886e953308241de86890d2216ec0298a99225221cc2c391bb069a116236ccf5123ca39cc914806b01150cf6184871714e60ef48da80531c46049419e8f5100d2065c0bc926486130ef434486910b7646d402e86c71d663a7c7548e9b0b0e0c240b380871d2e42cc3368eab049a19441ac8dac8613161c035805d1d3e0824052805305fa116205bc29317fa133c02e86d90e2e02dc0b8817502ce021c7568e650a2e12648598e8907e64a9205bc4cf17fa1b6438b8a730d8a04fc05e828f015e014c1848517090a39fc7818e6d1e2a01a407787190e3e202c3f286f50e1a02dc04c4e7f899e2ff436c871714e61b1409f80231df63c3c10483c91cfd3c3e1e48f4e9df70c2428b8485099e2ff436c871714e61b1409f80bd051e02bc02985791df6082478786e900d2065c39f92a30f761bf439080b71d020c0c07a40b78d2a1a2418b84cf00ba024c21f8403016e27ec85983809df7133c8f28e73243a08445534309899e2ff436c8a730d8a04fc147802300a60c247838f031e2647dc78f80690792472c2cc80991e461c1c110914c8613133c5fe86d90e2e29cc362813f051e02bc011830904123c3c73f83c91df64a3c7404e7fa51e39fa77dc19700d2014c2bc92a30dd2112439f8e8b0f760c0c8c44309899e3d447a791e51ce60c24035808b1df612141e74f0fa51e39ba77dcf2b0612065c95146d980ba3a7c7548ea71d36029410486d90a2e12947318c1d82e24a3a36cc05d051e3a740cb809300d63a7c10480a500a61b0c36280871d5e463495186d90c92192c4398245099a30725fec293077a2ff438b8ead099e29cc1478e231ea23bc678a92911d013ab602e86890d2605c40b380871cca145c2898529095929ce05180a514e6499a711c38b088e01ac362813f015e1c5c02980990e0e1c24385880b101a1ff437a86dd0e3a1cec6b58e2308f339b423c80ee9c471b1409f80bd015e1c5c0298197003200b47248e3904120c0c88c4d6b8d8a04fc05e8f2b1c8a356c7814c298a2e49d42894bfd80ba3aa414984cf00ba3a7c5fe851307c23ab429388e097fb017474d8209051e3a740cb844700d6029402986c3010e0f8c5148eb10af2192432e88e187ba3aaa05bc0b71e3239546ad8f54899f017404986c30d8a0a244708ea11f0204fc01184cf0bf227f620c8f6e899f133c470c28500ba1b0c36288e113fa438c20c8ea7004604fa4fec8e10512017404980530d2a1a2436289fd0e2e04fc18b8023015e0a0c5fe8517090a30bc6b585f91e2a3e7c7408197060630a40784d6b8e2e3cdc737817116ad30be0298e931e8a3c9c7d981710606065c44c8c298e3e1f9439e81eb183315e41e44bfd85061b1409f80af0e2e01740498053010e0cf45ab86db0a1a3c5474081970d9e0c0c5b780ed048a1c7c52687e505721cf45f0862703d52d5e362813f015e1c5c02e809300a601ac22585f91e0639bc18180ed0e3e1f9438680990146026c75d915b1c2d0cf602e80870d8a04fc057871700a63d147ee889900d2443438f87e50e1a0cf404c48e180ba1b0c5ab88e10a2e121428983bd05121a243498bfd0e2e49d25fec3bd236a01740298eb31d363aa44ee85870716473c1e18e990f26064c10187bb0e7e079a470c05d0d8623845abc41900460e4c883923291c31a241448691077a16ec02e80930d2a1a4c8da89fd0e2e0c5c2578283024a01a454c85f902f23eec74086cf11c12a66362813f015e1c5c02e80871d264954793830301160cf6051809b067927f614189dd80ba48d24d9c069011523862478d42824b1a2434883bd0b763cfc0a581249133014c749840d1e4d1fd60b88e931d02))))) (q (q (q (ReplayFast.packedGroup 6 0x1d143c0824904be098c1308dbb1b9a012409691311b7e02040598141025504b619a816d00ba372409683730a26145c9038537060612746e145818d8e19a47e68e371fc21084667450d8bf2478a206c4d723f21032284c5370a21091e36386c5087205742848335017214341818f191d72091c709450d8d8a399474282471c05142679d8ebb1e06385c7378421028a0c0c46043ff8d8a38c476a8fc5048f051421088d6825b14cc02e86c5152237d46f68dc90a3e304a05cc6c30d8a2dac5b2840116c101be141806e816f471403b406f8d221a2436186c500de0a24267816d02d613ec7b78f0b1e5e3e0473b91970bf216ec7b688790b0e04a4613406fa2ae1a5434480b7062e0a24267812d017201bc7b78f0b1f0239dc2fc8301016a015c02e8ddd077a1b0c3628b6b176e049c92088cf0a2e46dc24280f50e3e1f9439e911903bf07f4031406f8d2a1a2418b86c30d8a0cd40378f151d023efc02b8197016a0c0c5b78b6b0d9e18c47dd81eb0a2e1cfc24287bb0e4203d2037c6950d120c5c037814b85fa052a0bcc4d724920c0c78f406f866a1b0c362884b16ca2dac20184d70db217e420280b51e4e3f740cb8517090a4a0407a871f0e3a1f943fe86e30e921c9400c8249025600a4037825f02822af205cc12d05121a5434480b7062e1a4436185bb01723dbc7858f6d1f0239dc2c385f9231d02e634482890d2216ec09684cf0d2a02dc18b86c5066a02e478a8e811f7e05e41818b68817304b414484cf016e02e434486931851052e17f8e6c824708dc03140b9866a1a5434483170d2612bc05c82470246135c1ff8fdc825b0a2426786950d1202dc18b805d1baa3cbc79b8f031cde3d1402b80b50606112c09683bd0296145c242928101ea1c7c3f2873d03be42cc75d809d1c2e00fc03190bf03fa11e6771819303c9077e28b84990a2601746ea86910d121b1c79d85370142385c01f81df086a42d403182370b65077e01f81890105052e79f923f0d9e2ef2096c6910d123cd42dd814b09a62ed2091c9fb031a1b145b28c0b1e3e0c0c74540b98d2a1a2418b805d0d8a37446e18ddd1522048a05bc0b70512133c0968107016e0a2426781df232e0ef409686c308f23dbc76092411f0217e48ac80b9126a051470e4479a32e0ef426784790a12484c2864509866a1b0c362922c88f30cd48cb83bd0d8a3b6c92391590172236c0a28e36881b10347ee41df825a041c34486910b7604b436186c503be3dbc7858f6d1f0226dc2c385f908f1077e34486910b761b1419a81df1e2a3e7c7df926b0b0e1b3c1268fbb057e145c5f7835101f62da20efc3350d121a442dd86c30d8a091c2898517093a14dc0ef85090bf2309c3888f130af63c8a284cfb31fb20f7c7f04247866a1b0c36282470bf230cc367927c848f1a2434885bb1f663f7426b824703be1036299840d1f99133e8eb87a688f3309c0939159129d1036362833523f2304c28f8eda87ff17e493e42478d8a0cd48fc8c151e4e15fc7f041df846e199c88e85ee825b017434886890d861b146e88ddd1bd237f419a85f9182e2a448cb85bb24f2379206bc05d1b9202ac6f640b780ba37540838f3705123d142258f0300ae01746ea8e9d22ae3aec05b8099013a385c05cc03f22b2018c15a8954816f3d142258f0300ae1c2c3fe878f016e465c28b8f35090a0e2c0a583c2816f1c343f287b90e1220343918f4508963c0c7978f3f09ae281c09683ff002a48e2049c2490026065c0998f1509ae3c7a02ec0b705221b0c36280b9227a02dc02e8093051a3a72049c1df00ba3a7c74d82090d8602e48718ea707fa02dc04986910d12133c00580090b7616046a38971011a2a5447040b9816e0a34362840d027e006c010871703be02dc02e8093099e002c004833d048e456c04684d91c1e075417480b90bf2098c71240b98d8a04fc05791510282471c0ef80b9011e39146b5802d01ad091e05c805d012646cc2fc91b8817302e405b8291016e091c23c828714e511e605280b700ba20aa123c0b7051a11e40ef80b700ba024c029805b0d8a133c0058009067a113c22582470c6618ac31a86db041226fc12288a4899f0a5405b4479816e0a3423c806900d63cda23cc05d0126077c05b840d051a0a5419e800b0cea014c04c870710161bd46b585f924da3c52206c0b7051a0a544ee41df850e02de02e86c30d8a02dc750813f004627f402e80b70126077c19bcf0b06130a2c79785f905263e020efc06b00ba02dc3d88ea10d8a04fc05e8e4b22a205042678a730d9a3d1c6ad86f7101a1c040ef817302ca3de47608fb922b63874210807483bf133c05b8f4700ba1ec475086c5027e02f47258a731ab61bd440587190e0e01ac0578053013203bc22484850a2e3de205bc0b701731b0c871805d21a2008c1c991071d4a0f5c75340b780ba024c05b80b90516277438b87f5016e02e414589dd0d8a04fc05e80af0046133c53987170612014c02d81df1f3e3a0479b8069066e026446f910d1f6e10347dd433780a61c2c3fe871d066d077e05b80b905162774362813f017a02bc01184cf14e61c5c02e8093067a0c24029805b00d6077c04c91b50892112c21f8fdd1f9a103628b90b30932045a0efc05d01260a2c36c80530e161ff438e81df0bf23cd419bc0ef090a0f1a0efc70b0ffa1c74383880b0dea) (q (ReplayFast.packedGroup 6 0x2d4077871910161cac3ac817f055e05040a2825f0e23255470e46e982c6015c36186490af2145c8cb81e7090a39dc39f80b50f761c8407741278e161ff439d870710161cac0548163024e1b34289462b887e1b0c32586530c923df42bc85990a2e3db424291ae824f015c361864b054a19242bc86e880e3019c037805d02da01c40938711216618ac6f48f151ea23efc7db8057088a02b404c870b0ffa1c740838e8124d2459a437c36f10f219444378f1890f31b145f98c9d06ae2e02437caa90c52212e17e8b84817302e41a78b908a1b1b0c36283350a1920de3628f3b1c520cd4131836f149d20ae36186c50fea0d5c93f824c8feb2f4c31891228efb017436186c51baa37b419a85f915711c46038806f0d2a1a24388862b1ea23efc7dd86cf061e49a41b78b848e4701746ea8a9123f237d2388c06f06f91b8636186c5067a474c8f146db8d861b145f48bf109ae17e47ee412780de0e04038816d00ce01743158de91e2a3d447df8ecb00ae0dcc05481271f761b6c03685130d9a1cc43f2870d0ebe0264370922703fa47d236dcf511d9602a403386c31c4a05740a288f711e2144c31a8519146d049e7658fbf02da019c362910d0d9e026463a8bf70e0e049c405872b02f91b3628c81828c5701bc2698a468bf7051426988e88bdf194c7f0458580ba1b0c3628dfd1baa37242fc8335255101c6147807082f300fc097c5e700c501c603786950d121b140388f511e6e0cd4187837d24d204ae1b78b5e816702b4221809881273cdc7a886c70d8a4982038c06f00e204ac859812f0b0a17bc2fd8a470b0a0cd4859816d09ae024c406877d06de42cc0b69207020e05e2049c0670e461d1405980928bf742cc037805d1522291a2f7c33500de05b403386c70d861b1413e86cd04c6027c529883714ae135c2018f1f0132065c8f04585a1661612097d0b30bf504ae037816d00ce1b0c362838102563c0c7838eb9066a0dcc054885517e22fa420184d701323c7c383851310161464959412b80de0e04038816d00ce015c09585130a2e14642938485025e17bc19a81970c561b6c01f8a470e223b4c1b786c30d8a2fc42008be50862118c762864907d60f4c76c85991d911c4602b86c30d8a0dcc0548bf10802100c5f284630c92018c2bc81fd14511b6e293805d0d861b146e48df122960dcc5f88be90802100c5f292810862370c6f0919707a63792315c06f00e2015c09583810a2e144c28c812f0bde0cd42938ebf1eb2291c1b886c30d8a2fc42008be50862118c7a5864907d60f4c90e45ef8a26149c28c83810d861b147958ebb1e7a0dcc0548a470bde2fc4200840317ca4a242188f3507a63cc22f7c16d00ce1a54344812703021cc43f2870d0132100c9468b450493465c18b412f890a015c0b680670d8e1b0c362827d02ba17bc19a81970c5604bc36d8e0b04c6027c52b8249080604c236dc6db066a04bc0ae86c30d8a0dcc054922317e223541318403237e4a040818e028db701743628dc924be36ea315c3350d8a3afc70d814506e223522f7c16d00ce1b0c7958e171d76051404f8373030223c44748731080625d2096c70d013104ae02b806f070205b403386c30d8a04ac09683350b0a291c26b8ed506e602a45f8840301321c343f287810fe916163158f5c825b01b42299253148d04ae36386c504fa05740958335025a04bc26b8ed524be38c2097c6c517d2294c1b982631c1504b63628ebf1c363d740a284d711b504ae7958e171d763cfc0a2837309ae23a2038c06f02da019c34a86890d8a04b40388f191e063c1c21f80ad066a04ac09785130b0a1c4412f830f06fa0dbc42a912916be0c8c5fa45859e0e3c0c78c86c70d8a09f421c8e130842098c528412f8c563c7a095c0711e060cd40378f070d8a0e0475c837317d2135c2f78f1e80e301bc09680710256144c2948585025e1b6c38847f585fa481a3e1c43f227d1c460c489548db7065c19a805702da019c34a86890d8a097c12487470e8a0c3c3fe880d05fa1cec3be920722320cac5b6412f9e563cec79e80ad025d161628b84850a2614a427886c70d861b1413e84390db60cd42c28f551c52098c52b8a53080229422c2c43f0e22386c71680ad2502380c1ec85848e2310fc19a86c5014210849408a5104c6466236dcf2b1c2e3cec79e809f025f10fc94483d91e6904ae02b816d025e17ec19a81970c563f1421f80671eba02b404c8709101a1c8c3a282490167097c4aa913102823964059812a8bf718ac79f412f8d8e1b1413e8439025e0cd436685fb1eaa3f1413184d714a51b36718862b89ae291a2fdc6c5084229445fd826309ae3d72097c6950d121b1470b8f3f1e76135c2108bfb197e0d5c1878b8880e301bc096838100e204bc2f7c51307ff3e4428b412f80ae05b4033817b066a065c1ff8709101a1c8c3a2824904be25546d48141025e04ac05a924887ff091c7aa8ecf1f8a02a48f34247887e026405680ab1d7d05ee2998f2b1d763cfc79d837309ae147c634407180de0e0434a86890d8e10e40ae80710a26145c29b849d062e091a038c6c704fa1b1429985ef066a0ffc26b88db17f6304c5f48a5300e205ec70545ef8a663cac70b8ebb1e7e3cec21083730a3e30fa096c16d00ce01746e88ded1baa376402b80ad087e0cd40cb80990e121c3440687e50e46) (ReplayFast.packedGroup 6 0x25ca095c05d230a3772049c179066a04c4049806f05161a5434486c502f6078c083831105261b84124850d02563a02124c6c51d260dbc17f8b5e825747cc09541e382620df20bdc131012601bc145829300ba37646f486c71bfa1c8c859866d0ef905e6037828b026205b4049915700ba1a0434a86c71baa3cac79b817903fa08bc113837d04f63b8c179836f02f644c472282ed15ea044c8d5417b9c2e383c04f8aad14c220e4201912882f3024c02e806f051637540988f2b0d021a54344837d06de041c7378311021a47c417a8b83132e0ca4560412f81c6200a049c06f0516017436386c30262024c6ee8f6f1e8e3cbc1498f810bf202cc0318041008600fc8db827b1c1e46fc45340b39f020a2c7978f4700ba377436386c3045e089c3358f7d1dd609ec32782611569024e098838100de0a2c02e86c70d861b140598de91ea23b2c79b809306e60cd401f8bf717e20a4c7df86290c622fcc5f7812f0cd502ce098838100de0a2c34a86890d8e1b140bc84fb02f6092419a81e30166018c11782270cd609ec23482a912aa456418886e10a1a3b6c2f78f0085530a2c3638509087614340f990b4816701bc098828b070205e427d8249066a078c8da82a90d8e134c113827b12aa056c05986890d26456408884ad0a2d17be130922289a7134c0bc458581ee0332154c33502da0a2c8ab86910d12018c0fe822f044e16c4154862b0a131b1c13e86c51eca3b6c7079222881b066c0ec424982da0e0414591570d8e3cac7a28ebb089602a41b98249007e018c0fe822f044e19ac7a0864f10c64882124cebb02ba17ec70b417b89f601bc098838102f205b414586810d221b1c0bd840d066a078c2c2822f044e09ec2b885090db617bc12446db887e112c7e645ef8d8e021421a858187220eda124c06f051604c41c084fb081a0cd436386c30d8a10e4124885910b6100442b42498d8e01bc1458131070205e42c2822704f608bc0fe84fb081a0cd40b691570b0209240f986e10a1a17bc41b45098d8e09ec34481fd22ae1a448da85b1055216044aa815b0d121a4c8ac8111095a14222c0c6910d021b1c2b884390b0218ae12485f9143516160378131070205e414584fb081a134e19a81e300c51036363866d1e563d1475d8f3b06e619442698c7082f705ec20683351eba3b541b986da89f70a4c0374249849213ec75f809f1c1513ee054809d1c350aa6362805910aa45cc7a7424981321c1c40586ff04923afc7738e1b028a00d413280728493383c43941e38d8e1b0c3628041007e46dc02291bf0876236c46e840111ad05e6145805d1bb20a4c2c24131850a01ba093d1451db502ce0598ed51e7e0cd41b886da8167135c059833523f21b6c1b88eda81673d1475d86cf06e231d2038c131049d01be34a86890d8e01bc0388ea11d523a7c09380b3216605e4759866d061e0df443741799d3e42cc755805d1b8a3a6c02b806b1d4205e43e18171020e398a059c12700e23a6c754806b00de3a8474f86950d123abc0598eb30d9e0df4187836f109502ce757805d1b8a3a7c74d8ea10d2a1a2434980b306fa0c3c523836f05fa2e1427f84f516ea2de42968107095502ce7578ea1010e3a6c02b8e9f1d5602cc0bcc70b0ffa1cec74d80571d422a7417e911903c5049e0388e9b00ae3aa4035806f1d423a7c3d386c30d8a0e0474b816706e602a427d8179099e3acc22580990e0e202c3ac8127225247d412f862704ba064451441799d423a6c3d386950d1205e422384031d4e09243ce41798152059c03581790c96049c15441798152059c02b80990e1a1f943c0870710161d641b991f522d205e40f1c28f1d3905e61058eb100ba37143d386c5048a098c1ad8bf31c0e078c0bc8bee89f701bc0388e9f1d2e02a4750837302ce0e0474d80571d5201ac34a86890d861b14757918d01321c1c385880b0ffa1d6439d830f153a0bf48fa8b5f170a116432592770af2192475942a980ae1b0c324828f0af2487a093c05d1b8a07fc1058e99230e3ac2038c06f00ba1b1c03380711bba3dbc7858f4700ae049c0bb82a909f642cc7dc866d0c561c643e1462b9f023c2c348868902d639dc8cb85bb1eda493c2c38129049913ee154805d1bba3c2c34086950d123de426b86e9061e461c0868eeb05e6392c17688a515910aa67858f4700ae01746ee80670552081c27d816b113113ee289851902ee3ee4056843f00ba37743e187070e16202c3fe87a50f1e18ac43984610312097c210871085533d1c78584fb1ef20df443c88ab0d2a1a2418784d708923c2c02e8ddd00ce065c15481131eee237c32e8f7d0d7e22945dd48df977231c41908d7085533c2c103805700ba3774361864b0c9215e451482a916ee22961808899820e39da43ccf7909f601746ee805700ce3dcc05987198e161ff438e81071cee02d418080ec824f01c4785806f1e8e015c7b780671d82058c05481271f0225e404c870710161cac3ac8375040e0acc32586511ee61b3423546e99f023d1c34886890d8e19ac2d98f7d0c9e485a093cf471d8202a40b183811e16015c0338375040e21e47bc81270132111c7b686e9032e22aa374c0570dd2192c38c412781521c1c40587590566049c455487980ce1b0c362844909ae44a45f48c6f048a22aa38cc0a902c601746ee85130a2e465c28c84851cee))) (q (ReplayFast.packedGroup 6 0xdf434a868900de1c5c1888e8123e63dbc1b78b850d8a2d7c426817100aa048409d80a900e63cdc38a825f22ea18d41478fbe80e744641228094808301bc09086950d121c5c188813b00e60c24037804122b601cc70e915102a2392c01981210f6201540498f4700ba37740a0806b0d2a1a2438b83110d221b1c7858301040e021c04c8f2f0e2a457414782351f0219ac2d98f7d0c9e1fd45f04099813e44641318704810f01cc037805d01da3772039c04100de45440a8915b02421a543448717062204ec049837d0d8e01cc4fd84030802021c145827d013202cc09282271c1e0bfc093c6c5147e28f41a78a4c824b01bc049804100e603b6362813f0173006c03140b380de1c5c04981210d2a1a24188813b010e0a2c149833c81331b1c145827d00d61b147398e391c0639bc1b78033013e098c0958a6b149e0d6405b408780de048434a86890e2e0c4409d809306fa27ec201804100e61b1409f80af22a2456c03586c70d2602cc0a5817b087242cc08980870956062409280ed0e3e1f943868099024e027c05c8e2c824f3d747ac848b174e2eb2092ce731d1202e61b78ba72131010603781210d2a1a2438b83110276024c1be813d03fa01047608f47066e0dd409087b102ca0154035813b0d8a0c045bb8b5f080645d412f82450e2a3cba020c13d03fa01bc049812500d6048434a86890e2e0c4409d837d13f6100c020828b044e049c883817102421a543448717062204ec1be80af017a067c05c8eb71c7e0dbc17f9124817305c402a82ff0171067e0b88ebf1dce392417f84d2824f01ac38b8e651ce6078c1b9812a808301bc34a86890e2e0c44049837d027a04940cf8235008102e636280a906e644a404c8b5f0e1609143fe8e450e3a0282020c717024204ec093814b016627ec20180410d021a5434886c70d8a454409f8021015e02f40b082f500fe1c540ee856f086209240b880ed22e202e2124c2a91cdd091e1808207132d04f60378093024a04f4037412580ba04946ee419f87021c5c34a8689062e01ac0fe8121033e27ec20184050e2e02cc0f186c5027e02bc05e82471d723adc71f8303032600e40f2801906761cfa123c6c5027e02f48a8814102e21c5c059824701520dcc8af424781663c1c7248ee723ca064c89080a083c71c5c7328e731cd2059c05483732252097c13087151cdd01ce035915102a205048ad871700ba37646e191631b7636fc02a81710066078c0398701101a1c243e180991bda11248598df483c7017412f82630e2a3752095c28b0d86218414986d8824b1c5c02e8dd92296370c6e4817106e6471c6df80b100ba1c5c6e1805500d645440a0817d0e5e1cc43fe87e50e3a1c340778099090a112428b8df4817301ac12380991eaa02a476740a1816203b2049c28500de1c5c090805d0d021a5434483170126456c8a881510506078c05087b11bba3c2c70e8e4b1e5e08c43b882f51dd64574180824881431b1409f8283015e008c8ad812102761c5c34086910d121b1c349812b046208dc8ae857122fa0a242d980a12166044c1e484ab024a0bcc21d80b91f7e3a047128ef31f7609943678a7885e7008c00d83b68143052c050424985da289a0f1c06f0e2e1a5434483170d8a04fc00d81210276018c09540a181661b1c21c80b91e6e3efc7408fb71c4a01a40b880ed088a02848bd417b82f627ea095c05d1bd237542fc82891bf9024e03780931ede0a0c09087170d2a1a2418b813b1e5e17e41448f8081270a0c0494127825627ea049c68100de1c5c34a8689062e024c26782370d220a242d9823105e60dfc0fe812703c6471c08c82491e2a3b2c7df8ef31ca23ef41b882ed0afa2bba124c7170166048409d86d9017205c417f84fb08c6132424280f30e3e1f9439e911908f1078e3488689012608dc2d986950d0208c417981fd024204ec38b91c70232078c78a8fbf1de639447de824905da15f45a941e3a38e1c5c059812102761b1436c817105fe13ec09f846b004602bc29383c901da450c092412780de048438b86950d120c5c09d86c703c609fc33b812723723b2c7798e8124d239441b8850981624492267c06f0e2e1a543448317012604f6031804180821b1409e4125824a3cd2124c629105502e64fd86d90802092405c4127816601ac36c86db02e214242fc8e61024e02c4267450982e23c0c75d8f451e763b8c7a08303015615f41028458899f02cc03586d90db6026438587fd0e3a03b4124c3031e0617e479341e386fe01bc09087170d2a1a2418b813b0d8a078c7658f3724d20dc412441e393f61c5c059812102761b1c03584030802078c154817105fe02e421c867709f6446439f87bb099d13ee17f81711d72390c76f91d509a70dc489244cf8e1e1c8404c80ed016238fc0558e5485531b147368e6506e20bf4124cb5f048a28fa0f1c6910d021b1c2b880b31e063aec8d98e6f1e763b8c7a0830301560dc40c98a29170617045bd412b880204ac17f80b882f7100405cc0b916e105e602190be825739b4732837105fa2dc2059c05500ae39b2049c121027601746f482891bfa17e41418dd480df01bc14580930526133a049c06f0516024c7b78f2f050a04ac1498f810bf202ca098ca3315360c9c530412b812601bc1428f4705163cbc7b786c70d860a4c7c085f902563bac13d82610426) (q (ReplayFast.packedGroup 6 0x183c30a84109beb135c2034df1814e482231dc5f90c7537b687190e51bd318543054de5819204fa6f0c0552345377602880269bb315446eac6b90d3904ee155813b05a902262ba861f0c4202226e8c19504c2092a6e6c6510565372606180fe9b8b12641e64dc382ca45ec0794dbf8bfe36ee1a58243068536b61228629209936a61b182df068535ae03f81609ab7356c6b589930ba62d226b5c5dd0b9e262a6adcb591322175c5a34d478a86483a667c18d17f530ce17f902e985f14ec2af4c298b16309e39887c08de714ec3794c1781c60bd260ac6290da5302e30886ca97fb0e641e44bfb87062fde143837e97e715743c187d897d3069c66b43bb8c3219c21d9c3b3003e0eea5f2c42d07751f763ee8757212d2f86025842d176b0e4c1da4b918d3215d25b2c3ab0ab92d8636186ca96bf0b6417b4b5785b20bd25a2c0fb0d7612ba55ec2d714f12ae635d8310956b0b1c3354aad8ae21a7c554c6910d952a9e34b85710ade01441ca83b4953b06e40134a9985ae0bda548c7350e9d2a2627890f894f31aec07d831094e71a8436546018c52180252bc5490c11294e34386ca94a3062c1bf4a478a9a009a51bc2c7070528a60e08858944f1a7c19b4a1b8a9a152c013487180d601a4300486d90da137c4384a07848e1dda4fec2c5070527ee34f86ca84b309641a1433f859e0cfa4eec7a90fb11e4e02b8793235a45048d889bf801e079a4dbc06b08961e024bcc01b03a925d693d858a92e3012c04146df882a1b7c20c46ffa23e1bfa1adc37306b524d6350869f03b523de2a7860891c300fc04148df8c4610ea46ec2ff228d235e022812291570dcc0b38308914f03fc24e811e914b075c0ec82db05e9203e309880e8fab09840ca87d48fb7065c19a83030fb5226633f86ca8b53121428542a98aae0aa22d1c5a30b521a7243cc39d07361a72038c069066a01c2437c30301621c3c876914690c71c642854861841a1c3a42dc7c70769136e26d824e8fb71f6c127485985ae335a42bc6150c192156180870e8ccb11a433286ca9097199c23548378c361b2a05dc0bb01fd20ae02883b48e5b00b402f417f82fe01d47e8872c902715f43278638901f1524306480da1da07a2405c4a5079920161c887fc90070b3c19c47fd894a0f1a371d0d50dc51fee29684668cc7198c36547f7872212641e347f587220ed23f9c57d0c9e437c0f347e9891e03d23f3c391079d1f9625283ce8fbf12142bc83ce8fb70c543a347d59d1e092a386c70f21da1c323e9c6f900bd1f462b685808f9b185c13e433b80d209840ca833a8f8f0e5c1ca869c8f7b027c01a82670f791f168a086fd00bd0c568b5870e861b0c3434783148f871afc19747498e9247a41ad40ed82ea03b2039c05700e51efe05491608f7b01948c140b780ca02da3ddc0571451116602b84588f73013c86347b181ca42ea3d7c06921b51eae02c91928f4f16f4870479d8d8a439a050c16501411e6e0b291fc8f330194938405d80ba2a423c7c3f31ff9017e029805e83cb015c0f2407780ca01da125c069049504ce0338132881301ac20443c380b20f0a0f5c05703d5079e02b81e683d3015c0f440f580aa03d2077c05501dd03c602a80f081e70154079440780d6101a205c06b081501d60328074849f01a4127478d900a1fea3c5c8050fa11e1e40287ae8f0720143e24751901e1d423b5c7fd0ed51e0640592248efb202c3ef477990161e6a3b8c78d0f151dbe3c687788eaf1e343ab476d8f7e1ef23aac7bf0f551d163f987da8e871fcc3e9473f8fe61e6239dc7f30f8d19f6409867c8e6b204c3ea473190261f32391c7870fd11c7e3dd87e68e3b1eec3b747198fca1ee238bc7e50ed91c563f287308dbb203436e46e7901a1cd233ec7f70cf9006637380188dc71b8c00c46dd8dba0062184c0a300a60c22388c33502da0d6a387c05722311c3605a805522c91c2e02890bc8ae31a7c2b842f78d420bda305c6c30c150d1636283448c1b1b0c306456f8d3e15ba2bbc69f0aed15ce34f85728aeb1a7c2ba460f8d86183a304c6c30c110bd635082f485f31a8417c43498d8a0d221a1c6c50685021e1fe80868e13017473d47078d42434a382c399078d1c0602e8dfc8dd301746fa46e180ba37c236cc05d1bd919de02e8de88c5701746f245fb80ba37822f7c05d1bb1143602e8dd48a0301746e844fd80ba373227dc05d1b91134e02e8dc2899f01746df447980ba36ea202c05d1b890d6602e8ddc867b01746fc433b8e86092a19bc61f0d950c268d3805e8553155401342498c2a1b2a123c7f30ea9078e0528d5a833f188c13d417b80ae43120a5c0a906e60aaa09ec2fd012504ee8bf87448257188c21a41278a56143a092c023079103b6076808b01ea1404390809906c103b627f84fd23d60d82059c209241902663dd87828127015c0b692070126446204ac301154d024e39d87fd0efd021e143804080df13dc544404180ba1a5434486c70d8a01bc090871701260df4188813b008237a47b78f511d0247cc1b78b5f010e0a2c79b8245024e09f4897827a810f1a54344806f0e2e0c44049837d0d8a010474091f31ea23dbc1b78b5f02e2015402e8de9024204ec78a90b9048e021c765915b22a204fc7128151015e027c7288073224a3cdc7798235051e3ebc7df40878082024c7a890b91e2a) (ReplayFast.packedGroup 6 0x282a8c6c3191775460e4c9831f15a945fe14a866ca2fb17842e48a0ca2f71adc2dd51778cda0b0c2f85175863a0ca44d351739f363f32852d0a5192d34a627b8d28a2e30c745e5516f8fb21e0c74751698656260a8b3c329138d4596193832913a9458e00f81daa2c30c9c18e8b72a2bf0c9c63a4f9b864e3e6a8adc31d16ed45661938c6aa2af11cc013514d864e322a8a5c56f0aea07142f9514986422bba8a2cae506422b127ddcfbb15d9446e88d8aeaa2870c84564513f874210624fdc6c513f544de18e8bb68347068c0ce85709a37346c58451318b8a3a5a647c327191d44be2ed86c0a24b18b42e29116a247030c09c5121864e313a88ec31917bd446e1908acaa233173c32b510d89ba2cca881c327190d43e63eb90e78fda1952870c2c1038a0a0286dc6ad0c5a1b4268dc4dd1615344e68d862d1a25434e31486311b05431e31486311a29431627a84f719bd42fe23a869c8f4f03e4257478f8f4e1e3a85ec323159542ee6ba8daf1a9a0f042799086a17301441db50a5864a0c9c50e487f865621fa84cc32718a14216331856ea0eb0eac7c7503b8c4e3462817c3c10b1140b631485cf1e553ff674486c10d522c9a7f0c4bf16353f76229843c9fb718a488b4fcd99120c645e64ed3864e3b4a7e2c31917b53efe1938c5c9f673ecc6454c61864e31827dec74510321b4a7ddc32115993ee61d881d10ae93ede1938d9e9f670c9c6d14faf92ba034c6904fab8c5a384a63dcd89064e31ea7d3c32718ed35de2e48d769b8701546e149cf8652273a7d1c3ab1c0d3e7e2e88e929f370c745bd4f95858a0df27c6c31d17393e1605e80e89ef31ea43604f0395e62b4c1908b589df73b5c7ed851f1f8d3bce71a86d29da70c745bf4eb38d562b5a752c32115ad30a62258ea480e305b4038417f8b7e30a204ec09d02fd38763568f02812b083404a4dcd815a373270bc0571c3934d62218e1690df02a469a47f382e221ba03bc20b0fe500d601a80768dbb015c36e4ea987c63b4a753cef31df5135e0b784d680eb02a48fa4033806601d274ec5bf185d028602a80a08f33026c3cc4e9b80ce1b0c0358ea921c63a9c0348e9d05163a6c1478eb30d221a247bc4a578c26295a7c0c04903b93df62f383c8867f019c034833e9ef3161c2dd886c9eef0a641c04f7385820e027b7c1af04d93db616f830e9ed30a641c14f658042006c0ed4f61833607ea7aec3011e953d662a486130ae137e66fc860a9eab0c0410680b1005a3d548a3808f0f8b1f140f44f55841a20327a8c69b06253d3e130814a9e97064c10081e49e8f065c0f54f45809a03a247ec4df09da13ac47e4f418d661aa43578dae9e7f174479d4eeb8ba2171c2ed8d969dab1ae42a385b08f4f3b543d3478f9daa40043c790029dab3bac76a4f3d8d7612941894f3b8bbe176c5094cd38752334a79bc5651e6b39dc32b4f318d3a1f1c797c553004d3cae35290a50da13c9e2cc83c89e470bf422c48a38146017a44bc6150aaa103c304487d90fa3c8c44b81ad11453c8e0d481ab117521f643e888f035e21fa614c53b185e18b46144f1f8096020278ec58703cd3c66342867f095d05fe019817e9db3064c76c4f158e72079a789c16501523782787c173091e03ba785c3ef1f0501d60a680748dbb01a40cb86dc80eb027403a417f829a05fa769c3db1da51e6e30f85ea8dd70c0c3cd407784ce01da230c6eb08c13c1e0c981e49e0718b42c44f01814a08243c08de10dea000c02f4efb9df641cc1fb90749df70fb41f790889de70f5c1f183e120fd3bc67d083e91f053bae1f083dd07c64232773c1970f753b8e13388729dbf00541e14edb8c3a1b2a76cc1ff0f75021e04386769dab3b541f983f521113b5684183f721091e463c891ad21aa46c400680ee9da70f547f94ecf8a8e15c2765c6970d1612b2764c5f50be6151c2ba45b98a7615722dac5b90d1616d2762c6a50da13b06311807f087905ae0b58e249d7f06bc2b24ebb8c3215ba75cc34b062d3ade0f590ed01e93ac631081cf17232e4466b4eaf8a8e16da1adc16706b53ab60c981e69d57059c1b8915e9d4b102431c871f0f4539261b7821f0565135e26b8132816b05ac05a80f491bb05c405888dc956711cc1d0869c854f05c407a429d80d617e40cb829d0f76079c559874105461c8c31c429d853a092c3a68a550e4620841538638853b0a7c14e8e490c713a8635090a892c705744b181609d3f0c9c5914e998d8a1b2a74bc6a70d813a4e1d58e8f8a7a1572745c5fd226a1b42744c6a50d812ed62b8856f00a22ed25f9c6290a7a2fcc2fe4e858c4e150c2fe4e818c4601fc13e4e7f83560a6c1374e7b8c421b2a73bc7830fdd39ce08683829cdf1eb42494e6d831a0dfa548ca9104d139a6816830120751c760d5856480331c7400c4e65858e43fa731d0a30da539861ab8dac9cb318943694e558392394634c8cd68ecf1cec3b34e4b889618f4724c71f1035391629e855e9c8709142ff402b8056017a2c8c5910d3938fe3a287769c77061c1bf4e398c321b2a71bc1a103461a72718c069103538b629485149c53112c1c585870785389605a8de09c4701ac22487809c3b05d48d84e1b81ca0be270bc51b0a15384e35686d29c1f199c234481190221ffa705c5c9212a41242c390889c0f14f42b14e038cae37f637888069bf3)))) (q (q (ReplayFast.packedGroup 6 0x47e468352f58a7a205440c90ab0ea21f5c3788e0704de17f497a8658a6232a4c26f8a7ea61f31a426f8c4aa1a701ec0b04d85a1a636146c7496d835a25b235ac2cd0d6a1e32986c4e51a3d4c2e7c48e44a61313746ae4f378ba23cda97ac06d074a0ff497a4d2b89ea13dc695530789ca48e2982c4dd09ca29f291bc4e5246d01be27a806ea50313d49404fbd9f7a4c0e29e85fea60306bc13692ff9c8a4bf63ab87caa543139495052f989ca4be297dce770cb54bce27292f2a5f3137467852f789ba33ca97ac453086d4bce26e8b08a5e306bc2e18c2ea0ef21e41e750278a2612aa210c3a720f241dc2109026a5df11cc85752ed83921c1a975c2d9182d4ba60e48572a5cf11cc34e52e587fa0e9421a52e39616137c59452e199ee0a8453e52df89ba139467d52dd8542195a665cd0709d6332a663c4eb198d36163138d84a4d7498c6514dbf85060d0a6ddc7ed0fd61f5c85186d10dae19cc6df46018fda1fac3eb90a30c0236ec93552db960613ac58a52d98c521ac436852d7a4f237f489852d5900e4b4e3a1858aa5a30c6463252cf8a8e15ca966c187146d4b2e30c9192996f18642bb4ca3996e328a964ca371339346e9088d1aa58f18a432a52c5803a00941da4ca39946139c26e8ca09947328c2708cee9bab1a7c2a38dd4a58717a40e58576a5830ebc2ba5197a5820c848cb52c192f60cac56052bf8d621b4a95ec4c51a0d4aee14f8268a57312fc5e14eb38d823a2475952b797420c6c4f652b586520c744cc52b3863a267a958c4c518954abe9578b3f097e2c52957c4c509862c2a955c4c3172d4aa627284df18d14a9e952928da51a0c6418d89d2a54b0c9c194831d132d4a76193832913854a6e94e84bf098a4a6a950c4dd19ed0b961728342a53b4a84261929ca547061c0ad8dc902314a8667084bd1a094a7e1e385b4a53b12d469c529b897233aa94cc6a50d561a9c5eb52978a86189c2ff5295a52a2cd42798b26a52b13dc27a8b18a307460c57a52938bb617844c84995932a2bda173c1350f390b9617282e7004d427e22e909ea523139c26e8b88a51b26a41928b82a517106421d4fdd80da3f7271cc69f1c714a263148ec49c27150c3188dbf1c254a1635c81f30a8e17942d95283863a2ee2940c4f718b120ce35c88329edb0d8c7b6527f86c638ea93ec62910021ffc3eb90a30c021334762527b89fe3b1293cc62d0b8a195293bd1a3063a0c9c5bc5275878e16da939c2610cad49c618e8bbc97172ec42708b8aa4db0c745e2525f85be497a935c6290bfa19cc36951c586c636a435d91c4a4d333d493452638d3e498a67ac4e509ba33d2934cd531a0138761e08e1c8e6314ec74e87c10e76428c398880721b638742449130a4cf0d8c1bf52658726105a931c61f1d3134a63a88800999313d46944cbd997a138426e8cc8997b355c2738cbc8cf719ec1775261977631cc1a88d74a4bf47141a145538d72154c34e525d9abe13746be51a3a34631fa92dc4ff09ea34e28c6d18d18e5496692b8d5709c6250a92bc4dd09d224e2925c6970d1a492a92ac32b1309494e59584dd166d3a967528af69173494c45c84e31651494e26e84e9116d494618e8329134130fe9288c3f09c231a2928c4dd09ce30f2927c5d5098a157c926d0ad0d8125b60d7896c91d723a426e88eaa49707dc2dd52498c363a62698c4ff1a61491e2f48576a48b15340dc8570a48718642a385e30add490618c8a4aa133426458843a18c320e8291fccf309c2329a91eccfb247713846575239972a13745cb523794fa137453f5235970e13845ca4911a46a13742718910a46b33bc274890ea467312426e8c4aa463138461d522f89c232b2916ccf909ba3412915c2c3050148a65848af989c22be2913c4df1ad948962368d2c93f718644fd5223835e06b44b3492f89da24ba6a9c4df09ca354a497c4df09ca24ba910c4df09d632fa908c4df2421487e1c990b8a43b18c435686d0a433137c6af5217863a2ec290ac31d148946b60f991aca427262c1918acca42313ac57d520d89ca137c6ab520b98e60c94500520789d632f28fec4df09ca2ca28fdc32b130d32de26f84eb09ca32da8fcc4df09ca35628fbc4df1ae947d626f8b34932b0cac4ca51f388c610528f8c327139547be33f86830b6129b62778a6ca3db13ac484490589d624128f5c2431b512276276889c9193139446451e7864e234a8f2c8070e8616228f1c5430c6240ba523c5770ae20ec452351e1863a2e5a8efc2c706f9476e2f48670a3af1ae418951d589ca22e28e9c6bb01f612aa8e7c2c70cd9472e15f8382a393118c29751c788c619a28cdd19b15ed47161458f6ca37f175474951bb89de32928dcc4ef15f12406275890091c713ac47151b786422bb28dac31d174546ce19388ec8743009400f83a0a35f16f472cce590cd146b635c8f6c87430e841c985750ade17a40ea48ff91fe46b447c84e7122146b627484ef194523fe27584e509da23fa8d5c91b09de32b28d3cc3b09de23928d2c32715f146468a28b1522c3464462a5145a2c245128d1c3191785467e2e08e96a33b0ca44e4518f864e463a8cdc63115dd46663548c66971f0c645c75197864625fa4e7c327139d465619289de98870c9c62149c1865227028c9c5470bc615c24c0c32b130131061938c40a3230c645d0518f864a) (q (ReplayFast.packedGroup 6 0xc9c588502f864e2c4a816ccf709c232aa79bc5cf1d12201c37888010fae14f481686290cae17f426692e09d174cc466b4e03864243dc5db4dbb98ea31bc63886290b9e445c744834b1002493c1a14da9864231ba61bc321177111be237846d18b12ace87b8b9c8fb318a47018e888f1b31246298c570c02173c35286291d123cd432b84d184c249f2265cc5306422e7a0aac15509961a1c92492168997055416f82d9186e132c9138ab300dd132e68e8b151742348467c8d250a7a1ac4314878d09a2132c745478d8c521e343ec88170bfa133496c4c3785be0b6432cc5d322c2137c8c645d39666137c58a449b89be2cba166c627205d055690b82cd24d60554037849b0ba6118c26f86588e6b2aec0d78b588cb335d439a8d711b520eac31485d1048645ba2e9c06f03163e4224dc06f1a4a33e424d845308c634843148658893701bc0c5913b0a6e126c24e8c370ba6186c15f866d052a0e0261bcda906c64cca559c4df0e6b35d46b88bbb0c521cd42298f9f0ba21d3e85590e68e6b44ec27892d9102a42ac7cf45d3950a349467c8ba11a4218a42e984530cb317443a745d38c5214f489d84f1226a4b646dd88150ba242ac9398e4482ab0d1c913834700de1b140aa84630c3629cc91784df00da31cc54d8d75166606bc1d58e070f821f2c85187350eae384c73f826f1ace280414c8c3682ab0d1c992834702aa10de54884df068e35d45998d71035e0a8431482e787563cda0aad32502aa114c54884df1aea35c415086291f3e39dc32c4155a3d62a4426f86bb0d420b9c3628d751ae218a42e98a0105ea335c3ce933102aa2acc3e38436a3d72a4426f8d7524c22eec6b886b1260d2a4626f8c72868f01bc5428d251a3a315467c834708c62a446904347950a33e468e806f0d8a47ac9108d210c3614dc5398b15245e01b40a98346a4432a145488d1ca3d7131c0374a918ba20a8431486010cad298626f8a608e9f180432a45d38356174a166c2cd242d1ad635a84df24751ad69108cfa859b01bc3a7818b059a118c97a42cda4d61d3c8fb82cd1f764ce427f8c1709be1abc29e8d21162a18a43688815102e1f5c35a930323d62e82166c06f031633e454d8d2d1ae21abc3148c17166606bc3b182cd177636a41b1824307024c0c14c8a908e9f1d3c935d2271a391d3e03791f724d61d3c9174347868e090c86785bd26011d3e362861b14e6118c987874f2673137c675474fa61e1abc26f806d150a1d3c58a530f80da2a6c6968b330d5e1d3e3a7815325eb145c2994e59a5fa09ba3a7c1af068a0d1c1a5824304da4c043a785bd21463962935d1f724d6137c3eecc73153634b46b882a10d5e18a49878b33035e4bd4369834b0686090c3ee9302a61f34b43578a9b18e64c1c87b9260a60f18a415086d317d24bd2935cceb150a315469086af19f213fc54981a7035e335c58a51f7a3ee3492917c61b08c61b7e36f84389ed33da432b46018c5236ec2668600a42f481c26f922ea40f481c67c4fbb88de11c4675406f80de3eec9358e6319f93eee037926b25f13e6e2728c4c9e5f3e6c7dd406fa45a3cbc03782df242e0c745d8cbb1172d485e797806f05b24b8a7c6cf8d16213cbe797922d00de0b7c9834f2f9e5e01ba8d1c983146e2c4a797c2d925e52f1635b869d178315447974a938c520a8497a86d080df4cf4037922d15264c3c18e927f17812a4e549930f245a4cf40378bc52672468c26f91c5242d4ce6194933f030e28dc85084c30b9e14f453f8ce119de06bc27f855f1f124a225e2cd07063a47145e24a93a61e48b499e806f26721a949a184df06522a4c4fc81af030e4cec79a53438d4a29fc9a0c1af0baa3cd2987d22d267a01bc193930ea67f279425b89ee9a0f341c25b8d3a9d73154c01344938f5a428c23884ff09261b540758eb8a67b305c03792e2a677173c51b8d54a67301bc8fc53178a06124a037c4dd00dd2a0e4b58a371505297e1938a5ea49f090c3eb9302a2bf06ac98b4cf381d60c32037cc17245a457c03792df19e6493c18e91c5176d493e8af806f238a48b496f86a5182e33cc9279214a66f02b48944cf3961213045978a978baa3a2440090ab237d01be8af922d182e4b7c979933b1b520a2c7b686b919ea4cdc3528cf300de4ce454b4cf3835e3cd42e084e519e54cee89b92150d4a493e29e81af249d4ce631885c11e554cd651b8984a2bf305c0989335035e457c91686a5064e31bc29e924ea66f12ec2608cdea2bf4cd48af922c9cdf39bc3ff5335982e4bca999c28b062d4cc60db81c7004d271e4e3832113394cbe4e1832113314cb61938b349d4b3a9418e832717094cae1938b168f1b0b34358878c971f2e3c62253298d7643f2916d20d24594c9e30d843ca64b137c54d51358c524b6489a85fe9f4f3e9c59b52ff864e2c328f0c6ed185d468e8e291e0a12f4bfc84b515ba3462cfa8a1d15b064e450a8add15b15d14906534924114713f167e28b54a23b44745ac4b8f971e2c0a991d18d16654c86521831d145d4c1e18e9306a63f0c84628531d945e0c9c52e516fa2de4c0a98dc0ad0ca221ca98cc61b0875349e26f8d269763137c5d853178bae3cd298ac3b708694c4e1938a2e9e6b1b048568e449cc7137c6a747eb9cc61faa2e9c5d3054a3cd472247638a7a11b433e87c10ec6381c24082eea3f3) (ReplayFast.packedGroup 6 0x455430c869f04be01fc20a86cb0d861a442ba841704ea4b8433b80410a1a1c041b58291079217e417d85010c56065c3d58a8b049548961ea8ffa9f773eec9128cf8882b01fc8e092430c321a7c2a58575039e10dc99e86cb0d261a2432c841507460104148831301f60f3285dc51121754cf630c869f267936ee7448f2b0ffe36ec85189cf065248744e6497d864e25f4195898f0c62263299ec6950d954cee4f684bf14154ce6322866aa53342bc9809298a6671ae4964869ca56340bc958532d850a16ca927d3012532009a63fcc7f18a925f6927897d069e445a614c5f9185149f626480f901b649f40664c7f89ca31fa453c8a702294cae3218a56a64b27d41928c64a64313948b4531da4aa2b9c98ac329138945a694e916915c94b7e62a834f180d47e696f91f8a6270c4c063869ca61f0d3c64b530795c209145aa52f59b6a091461c529981be0bd28e0d1552532012c8e08085085a021c71c50bf8d7642fa728ce510ae1470694c92f5085a4702980c2db05ba009a97ad2990c321a7c97091c30cd94b2617092c8a5c34ae43655237a46e2a9296cc0f7022d4a665f0929904ee15b430c869f25794b261718026a57b1b2c33592b9852a010236bc6d10dae1ab4615834f19213c0602b8f00a53301fc93f9265253149561939254a5632fd41ab8b82a54b13dc6964cefa18a33ba94cc61925320ae413d497d864e0cac4be52998c321a7c1469164a337119c3364dbba3362bc26a1cdbb1a854a3627284e7195d49fe30c8a92a4fb054c0618114a4e72aa42b8516580821b2a4cac99522ca28941928c9ea4d71aec23a82e30d39498623884ff21e9497e9578327231d493e1958327247717244c6522f827e057a913d18f255e0c9c957918f214a12fc6dd5183a306130c95e50bba1763642910d0a518a947ae03f8438a36b03ec18651af81c60be28d1c69b061d4676957918f064e0c648cbd2b91741463e8c78c55097e31fa8c7c4c32561460e69284bf1b21457e64f84c318ad44de94c86c0a26b315c26f8c74a06b0dbc1b8903499df338427f8ceea1cf2f9c1ab8b72a14b27b41928b14a05f0d441a78b6c9f1b137c60d40bf817e030434e4995932a2d720acc13f02b136ee8c7919d18fd350e59f898906562baa58cc34f1f552a4e34f8b6094bf1a9c6a146598cb24a348c14a31a656315a32cd2a5232d10de34f81558c2e2d8203dc07b00de062c1b2837e80f701ec258806f02aa0d1e23187dc82ab01ec32c8155068e130c62890f721cd0d1e93581558cb2055403d8347086e28c487b84df026128c687b931c886f130c35d90f7152610dc300d02f18a510de16f86010b9e2b9462b81af0d4a39143e0925f21460d2c60a4347868e4c945424347868e196487b815505be10da1a3c65902aa0b7c1a3415580f6196487b815524d6426425b8c610935055603d865921ee0b7c0aa8b19263a12dc52f8a30963336ec26f84b716320c9c62c4dbb952636ec81786018c024caa6ddc53d15ca315c6298c47035e1a942e7862909fe157c7c486d0952736ec62441558cb20b7c549815509be2a12549c65921ee0b7c54984df02a9180615086290c024462549c1551a4a2c5462a8d2119d606bc35784ff15251966975865900f63dde26191449e6f20548558e8e9da7130c25e8ce69d6712f46234cdf898612f466f4659a5d61962709c4290d95380e35b85b298df3a24360832723312e2659884e116012c162708b04965f145c2984af98d5a3502559d0a516a906b60d781ad12ed2a0e2fa85b08fbb062429b44d18a7a17f2249c5c31b5505563ee8d7480f701ec93f849302aa4bac7c684df165d124e037807b02aa2be434382d905be1344541924909be484418e849295070b640c5864b05be2e24517832915051346037807b15f20b7c16c81551566134257cc07b02aa305c57c927f18de4c8426f91ea98df01bc5c484df031631bc352915f25921a948af831d259a261a637d27116692e260c58b890d4a457c6378a37133131be325818b063a468a5c4d1b5162d2be603d8c1702aa49fc268806f1567062c26f8af9063a2cc45598b3489a34c8463784d1173e2b145c48ba289a31aac18e8b13162e173c2688eb298df2c2467b8cfb171306bc2e786a51e692be65dc8bbd1567173c7ed87d906963dda268c7d909a23cd254bc4df092713ac5c4407b892601ec16f82d9242a0552249c15500f60b6416f914480f7055403d8493152e44d45304a9794c2137c7014a6189be31ba249cc5121ce31441908ab280f701ec26f849302aa01ec60b8a972659124e03d8a6102aa01ec60b84df09251e363528801102a46bc360449395d23b4c63a407b8f1a055460b8f37226e4c4c0aa8dbb00f60c9c57c407b82aa36ec193806f245e01ec92486830cfe118c30d8155162e1a948af898309263a242de90ce8927186c40087ff0fae428c7098b0f03e6179c24985b7160e438c1e29314a26f305c62b8ae514ba3b4e352934095a33b4c190832715a12cbe89b8b2e9da73b4c578521589be450a8f5d21514653cde60b91449b770c9c584478d82aa305c3c68dbb1e6e0c9c8c6c4df16613cde8178dbb98a6137c6dd478d82aa305c3c68f37226a463419385cf14763f6c1b787d8a31b0c9c2e782a10fb247d279bd0e71e6e4caa3c6cdbb09be31443c68a5ca26b137c1938b2ea1cf))) (q (ReplayFast.packedGroup 6 0x3f41e484ac879703f418943a1a59242fa0a9c61901ae17a41d0856f0a961a6434b924323264914877841312ca470401380db2116054c06680f701f213241e585691d4a42ea2b4c51109920dac614925b206e41f484883d5210d054e06d861901ae17a42b7854b2516470406181530ad2132408c45698a96490c3d343a1874215a434c869708260ebc8c9861901ae17a44b291c1148e036c845902f019a03dc07c84c91c1540be34586990186411c1b59135147631fc81790931aae144c2649068a127151c3d3c3c90a261e9a845c68b0d2e12c494d80f9204d413e07b8312a08f07bc189478981f6474c34d8ab88743035c20991c10c3217a492283af004e036c2b881a7232625941d0815f02b601b4218878909924a6c70592c901ee48c408d9035844e0c4a705c51106d647e451d8c299aae31fc81790688f1305dc01380db08ea03e491880cd204e4b240899135147648dc63f902f0f120a643378293047d1e261bb87890ea209ba51dd14509ca496a1d0c0d70826470430c85e9248a0ebc01380db0ae2464c877825d12ca106c325869f018640d4264929b0a220e8408d8119044e08c40a983c722ca0dac14a90531852382c51d90ba9c174a6c2648d57244e0c9c7054c29a09e421c8499091208e422c2bf838b1851489e81b92269c17382c63684dd18f140d606b8413238218642f49245075e009c06480c3232643bc4b2869f074240d485f8675157144d689a919723ed492615e823f052619aa918c68d0d1e03328e0c61907624b0a877c0d7082618642f485490ade4cac21382bd0c8619ba4b2c5e90c321a7c16390ef0d9619c42b7843112c9464e209869f2491104e30c80d70bd21a7c20981c524e5414e35c81f324e940de9529280a06b0dac8b25029831628da5dad33d18a92d4e81a8bb4947740dc1938a3b20522d4a81bcc9314d640a62e49028976b414c1ba903688271a7c30c80d70bd2464c8e08bb508264bba61ed231187a13ac62452efa57a1b2c1188086a4b749dc88d52279c162ce28e0c5770ae2152c1da519786420c9c56b51938c32035c2f481cb2586011412082850479421634c868b062132360f681a495f31a9457c45ab8b561a725f0c18b02c12ed630c8549176a4caa4d5c5e90c32464c2a381f30346072c3fa41a38d7216da0acc9ab232d035e06b861902b2068c0e792268acf15340de85708347035c5f0815925de196430c856724b609f4140828b03460744146830d01ee4704013456781ae056430c82b904fa0a0414585670ada42141468c8ca5df056406b86190d3e496c9a092eea54b0c9c94a525b857205626abd25b254a355a5f1cbe3193d4d060c48784a5df09f4147919aa5cf1aec973458581b6161252fcf4114bd489e15c828082b32f840ac812f0c32464c92180510a8e178c32c81d50d7207dc4bec6450b6505660978be101ae186434f865912fa12c49138e9925de48840c4853708c605649a0933d896a31920acc18901f604740ac8062a5df130c8b4497d81ae4bbc4be861908c610e421e83af21a238e24bec69f0c323a645f0927f12fa48849a0933c92fb26548b4897d09d627029a0c4eb232b4654581533d89d631124e0c9c115c54bbe5f08d4325de4cf2990d20b1665390e2a18e42a60f07540cd9328a2cf459c57452ef97c24aae9908d42a53f0b5c6ec52998c86182a946c24504d13ace2618eb2a463137c91850858c321a7c842843c89b317bc26c8478a4fb114c1fd514f8c82182a821c28b229d332e9468cca8f4f15343d35029a0b240a41338263208627f482843a18742106251ec351069e28f28ecca5d09ca298a8e0c54b075e15ba8a7c5b51c061c12712ce03253d1e163c286ca88270e842094dbb85060a243054159803603840ac44d9851a1364131850c97c3035c30c869f12ca1b2a1c0c187070127f60ce825c92f300844bc4965830e1e164b2815c8db70e4c01344d3898a130c60144cf8e461e121ffc0b101dd055e162828081af035c097c6190d3e04bc36540d78c3236ec1ff91550d3e1b2c34884fd0aea15c406b818b2395035e5f0915501ae1b8495782ed099e055c043838281af2f8433b806b0d2a1a4c264927d090a061c88384fb13fa0e0c202815b2386197c0b1810501ae1b6c71284d29b7701241ff91550c321a7c36586c31b76062c4fe838303aa009420c80869b770ffc0248dbb010a061c4fe4dbb87fe1a7c30c86cb0092455403f81d5033636ec370929b1c76061c34a9329229d36ee34a84c9030e4ca48a7837e97234c1c51c4aa98bf2092a4fdd0d1008110461cf84109357131495544158d3e42fc97743ff93f6470430c869f07fe2aa42ba43ff9356062420a804916c20ffc2994af99e822be25b0c463010926ae8e0861913562d845c8922696c326ac8e0861916c22e465c8804925312d8630c869f16c2196420a91c1248618648ec85750aee1a642a685bd04ba36ec99fc0fb26524bd61488ab8a3b319644d584152382490c30c804903aa4764964854d033615bc2de93291b7726546a184c90a224cfc9408dbb209e29a497a8ab2a67f350c4ca897d267b139491052f5848a2fd261cd2f5157d2f8e61c834d17c51e9e34586970f4e009a970c13f02b52a2e19189c309ca27224d5c025082a007c30c91c10a9615d40ea8c170d2a29ca20bc32b064226aa20ad1c12486) (q (ReplayFast.packedGroup 6 0x12ac29880f9031204e25b0ceb30d420c9c2618b06969b050c35088b51eee11f467548b58cfe1a1c5a6414389624d249a993570d3e19fc34386c906d20a3415e8291052a19ac189866d0bce03dc23183cd0766050c0c48107124a492499f858707a63c320a1c0cf0d921a8408f8061230e09ec5b08161267a04dc0a1892b064e22d29abc67f0d0e4d5614890fca6a71a847bb934909624d4c29b8463242d4d4e350818926a64d469a88b24a6a719fc34386c90d0a0dac3ce82bd052a19b4295912309554d4667580d312554d26258867f0d0a4a6c813929b01f61a848ce8a37030e244299fc3d31f3149266f183ed1f0525f64a180d31a0924263649248828f4cfc4be86bf269216f41ef83f707d612c40a38908a69f01142c049098962033c4849351146e4d3c08c53518d4219fc34386c9020e0af433582950622477c8ce534f8d4203ec8ce534d8d3e1602484c6c91bbe378c85a8645057a19aa0a3c6c9219e033c34f867f0d0a118c1d98f831bbe4d2c4708e1f028e041c29584aa828f118c3648ec3029a439415e89091f0e19ac3218146a697062429884a502314d269a4847d268f1a7c9a353498d3e11f42ea85db1a194d1e68785d11a414d060c3811e8b8b1a7c9a085c50b9e34229a0c69f1a1a170468a497da67e1afc34f8d3d0b7a1a0c33f85c30ba235046a481f112f9248e0698922a67f4d0423f933ea6834cfc261934109624cfc350899301a6225406784bf141606249a153418bb24d029a2c6c9219d4d0e0b09155023d4d06258933f019e1a7c35084c3097e0fdc79f8b491afa367c069894b0312058429b915508c60ecc6ef533f8d3e4cfc2ec85e11a1d4cfe34f89e70baa27b2492c6a1124a2c7c0698ce492431a844908b1b01a6338299ec6a1188e2b9c06988e6832b02b40ca43178d720c5a985d30b18294cde2a7860aa29f0a648a75097848a425a995c4990e094c5e0e292fb8c4215c21d0c3a1004d4bbe97d8564859b171c16647bd86e61ef285bce55042a42da96ac6af262e1b52961c46d0d5e0b4c27b84b3262d00fe01f8084a54b0124042527993f60e4c0205273a37e130c926524586ae0b4419c51a381f6046a849c54f21253a5630f85769c13190447b4c938d1a468a5f7cc9317de0d5c5be4e0583e608ea0a3c959080224e20a1c1431d2a05347024143828e050c7044811878e007c03183671021464e80b83d3203117762ee85de941b284c4c981af12ed06a60d481ab169117762ee91931422171450651938b82173c50b45dd8b96175c2ee8d948bbf177c50985d11441177e2ef85d91b3d39560178e54a2571c543af512784121bea85bd20505553c56895805e9cab085402f4405a2a21012332c6cb085e19925b8c715030506568938dcc82770654130813a9643404c806833b20211f6e80a90072012403c3ed901095c705945909146958701a4130912894ef15e47564a7187320f3a537c2d7009a0bd200bc011002e1eea26ac61909a929063099192883f151c20f46dd88a218fa368c6dd1e2913e631784f90da128b65168b71064e2b0a516c321063a2b8a4d5c0fb023925a653b9273248a29dc4b48a2d0baa17245378a7124860c744d58a4094eb48dc964932892d329dc4b485bd216e29c42e085c514de29d40e486191caa15c285bd279216d4a7e980802701ba0bd293cc96903924b2c939c5db14e925a69398a4112d20c8c53b527394ee491416b9109216d49164b485e114ed48de2a883c50b6d48c616b933ea16f175453743978c32072492290b70ae20bdc1cb804f01ba009a913c6a1253d39de32a8e770ab948963478cd6a3a7173c1d584c30aca42b489751c18c5a3a7473b9118a33f0d9c8ef510b900e467a802c2c70bd20d9c0f783329d0b153c2d94975851a46d2398c5c50e611f3e1b3830d020e0dea3dbc44302ea4cda3a4c7431031135616385e90cd5107e2f28570871f072442c4333861a47341bd42d59f563e2474e41998c9617dc2bc86490a8607f431486a52382066432b87ef0f1616242c5820d07a617cc84091132009066635286290a86442c60a928902ea47041958323053e081c2c587cf0f161f5c3f78e850bfe49e4224851b033225d4243838f09aa141c3db921b083e101a0ccc33303321d2416a51c18a8618a435287d90d82081c96a49a3863a268a8a7c53d0e761d148a7855e9ed318a4352837f0696305440c86f11ed143e687c85fc9923014436d4bd597aa324418c8b5090c3168485a47e98602218237fc39921c637b42a783ce814305cc3f4403380661bfc05051a98a4e119a8c9c5490c15459634c868b0625453e98181a7048609ea877c61d058a19aa85fc083050142ee87981da82ff1ab40bf40b3860202ca849c611229d24be03f88de922324bc4884fb98c463ee201ac09f0069159e310856681db01540764e4b80d6392a3c8c0550f21424617e8f06a117206c3b08e48a10f161c71491a903d141f60b283fe8df71cf437d805f000a079a0b5c06702d540de3108e98a05f13ac5ce4ea78382335a752c6250ca9394602783b49c1718642f485709853070438348cf919e138c5db481185760dea209c4c3098a34020a9c8111d11035e30c80d70bd2054c0e48e5082a7035c30c841302a601fc0e2922a92cb118c867415381ae104c0a984630c3217a486747a79d4e3fd491290028ad3) (ReplayFast.packedGroup 6 0x12fc194831d0286051c7bd8df11f8e37dc053872d0dea447c99f81091d1937c625f8329064e0c740a181471be23dec17691c9256e08946e58ef5014e1cb437a911f267e042473352b78d3e19fc34385d50bb643f45e582c716f5472634f86870baa26844e5837914f13dee1768fd31f823bdc0bc83f51bdd12fe0a38143239212fc7e9869f0d4217549a285db168d12fe8e481470d3e1b2435084bf0baa176c8678b4692471a7c35085d50b922d0a25fc1471f8e050c6f884bf03fa04240898e8d1bee029c39686f5223e248c1438f7aa393050c0a38df10d424724904cb5924124adc7e3845d098e2cfa95bc69f0d4217445a452098d3e1a845a485d11fa547260a393449ecb2c5473ac4c71ab7139459f40ef816205cc07744bf8d3e1b2435084bf13262d246ad84c702262cfc2ec8fc71bee11741068b591e420a4c3344d5b8d3e1a846ad44bf8d3e1a8425f8d5b9fa64d146ad44bf8d0e1a848e48113098e0424343837914f212fc4bdc28508fd12fe34f86a112f62b2c56685d71f8e37dc22e821915a612fc77e4df1828e050c34f867f0d0e1a846f88b1d164a39d44c292550bae0c8c5738fd3158e0de408483109ceb07f43508df1164a051c73a810902263d947e38e8d1bee02c401680a700be1bd488f80f112460c847bd837915cd3d963508b250d3e3c262ea8b1c9ceb1a84592869f163a050c2ea8fd29be337c469ccceb0dae06242728d389be30c9c59d82ed028623746f88379188e4cf40c484e518b537c633f868706220c3c08482251ded2cee7e68a3b01a62cec194818711112cee0c386d694774c941939314828f0a1c0a381430d3e19fc34386a1147604246f882ed1dee08cc7b28b3b01fd39ae1ee8fa49be33dd433f86870d4237c459d8ac69be31a84592832305fa26141168f1a947719fc34386a1062228ec5928ac7064611fc116898494771a1c33f831111ba2eb423f831b045a27d246ec31d064e2e4c5ba80d3030e23120a3c147045a08cc11b81fd028623747e08f1b1bde3bdc05392090dea1fc484882871ee923760a3822d046608dc0fe869f02120a1c23f8a3b06da0b1c2f585791cea37c446e8edd0a1239aa6f8c17111ba39aa51dca3b028d23760f4873d0fe2435437a88dd1b823a0c6f88e669ceb3c2473a8f551bb511fe23f8f09060239d2924c04b087128ee263822d0d0e4ca43509191241a1a8451d41478d0e1a840a391c98cb20a1c53c4fe18d421a1c92444bf858a075a23fc2ff05fa39aa0a3c69f057e17d20a1c143028e47247f09351097e03ec23f52b58d424ad495b8b14a56b4ad43508983958a0c8c4c150bd865242f225fc4b126a511fe35092af097e11fa9a9c67f0d0a409a9a8c67f0d0e1a840c3865926974d5453c4fe1a392051c0a186a11f9a3f849a581871a861304992534b82863f348e4934a9fc31a847f08b06a697248426086d6a693029c0528f52a6834814159533f816203c28e4c147031a050c34386a12392492632c935714f147260a38189031a050c35086d724aa4cf20a3c4b1019e051c08f517b84ee075a376c6a1160e03ec5624147819e051c3764fcd8d4227846758329160d3dde19489988ddb12c408c8bfb1eed11fe0ac831b063a27b20a3c143028e11fc8898ec31f2e11fc25880cf0d3e1b243509155033a17d40b084bf0a6e444c3338eed0dda387a43ec14d10f912fe35092af01a612fc26189428ddb0534140887c833b1a8434f804303b606740eb86c922aa05e413e447d8dda15720a1c47d0286051c34f86870d423f348bd8ccf255e4a6c8e485eb0b42461c11b93290706056408382ed1dba0c0473351c9a2f6333c030934d1f2e11ac1f28fc6a2f712c40679341023e063448851619f2e411e028934c9f9b11f48238fcd17f5411e23e81430962033c34f86830cfe1a84342811f031a4abc94d82ed0952430c3c785eb208e0df414a917b0452372c8a2ceef07ba3bd2823c289045a45ea7e6c4b10cfe1a140c68b61820e12b494d447da28a01847e6934d16c211f4258867f0d0a3ddc2568cea96c312c433f868516c2130c7bb84ac9f9b051c33f86870d423f347cb847f1eee411c8c84fcda28a1a848c3822f046e45847e682ed15ca130c57a51618cfe1a1c3508eed08fe3ddc18991909f9b45841768fcca2c31a1c350932922c211fc8c851618d423c347a482ed23220dd42618ec315aa041c1808e78a2bf0fb41f98f8aa28b12c4067811b08fa3dda88ec6f500bd3f363508b6116493dde350919101f62d846754b5588620eca4b8c43112e12d3634f86a11692034c4a5492382e20ffa484c6a1223922d634f86a11f9a2d2236bc6a126a10d1634f86a112462c720a1d3491cca4d24258869f0cfe1a843428143169a0af445a8345095614c48e4852f020e0ecc484865d232211fc7c98f991e923d9c367836f22bd0d165a6934909e20d140a181470962033c45a9249267e3ddc31286452696451436b847d12351b5e34f86a126a61b5c40a90ab22c22d2458a8e9316a945860699160a6a71a845ae80d31a494d2e33f86850312056c896934b0959451623e86a122894cfe34186c9253149261478f77a6920af4364866d08c6050c45a92170d42450c2708a2c868b12c45a681432692033c34386c9068a0d0c7bb8283051e094433684630a5604648918161007e047a7bbc67f0d0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9c94a815289eb01cc37785330286033c08f811509ea132225fc69f0d422c7425f85d7266913d624f80fb107a0d2c51d84f50d3e1a842ea85e10bb6262c51b8b4689eb1a7c35084f5159a2424191898b169628dc88b862512f913d629986a10cbe2b2c56b815309ea2b2232fc6ab064614cc35089090d82201c378865f12fa28dc95a8b2389ca26224bec69f0d0619fc2fa85eb045a16ea32fc2990c4a197c88b911916b524266fb91c91f8d20f6350837f242a2b92377c0730286033c377883d023e237624e8114907b1a7c34386a1050e0dfc53c8aed0cb22b04115823708fe1e662ea810b1fa51bbe03981430d422b9c1bf834b0d4213c4377873b82a62c9a377c6c90b7a433c25f456186e20dbc75e41479b8e0dd46eb40738e762c8c2b08073028e050c46e87991a42034c4ae818719361bbc48447998286051c039856116461cec46e82ed0d3e1e640898109098e1bbc2f585f50af220f44be818708ba49da4bec45d12f920f66f58ef51d0608a47aa8f168f33050c0a380730ac22c8c39d88dd05da1a1c7e08f571dee19447eb8799052a0df453c8f751fc22e0c17e82291e351e660a18147052a20f2381c7030f3123763508b591a722bd46ad8fc11eae20f432888dc9ab71a847b24d398d422c540c68d5a8e77051c364866d0e762dbe14a837c8e77050c0a3807316461cec3508af5162a2dbc73a883c96df051c364917e907b3d5c1b78f748e7701cc5b78b23107a246c39d818d09d2341239dc2ed1646158403981470cfe1a1c3508c5523220c64192873b214920f633f86870d42061c62a9191107a42925b7c0d300e6137c906818912711cee87e80fb045208bc39d4b2380e634e22b0c0731a72051c364867100e6050c2b082ed16463f4c08992b696471b24338856105da1a7c33f8685268e2c8c08981071f823d5c2568ef70ca6010c6cf934d20e92c8e17686c90ce22c8c1fa8ef516770fbc1fa83e31f16411c7d04b23a68e1a7c6f58dd71b96194c6cf83ab07b6377c8238de28ac31a8490440ef88ba2baa039c0ef00e6158451dc6a1124b0524572492195ca1394575456181de01cc0a381430d420c842b0864b124216f43779191158e248c26384e51595248e3508fc11eae19441b79117232d1bbe34f85f50bd61bbc0848fc11eae02b449249218ac2192c190832b01de051c0a1867f0d0e1a844919255158e12fc7e9810912420c4a491c1430d42248c51d85db1fa63f1c574c4c708ba2b2a51dc67f0d0e248487e49238c961a849498fd31f8e117426389889243050c0f989231241158619580ef028e050c34f86c90d4215843388b4713221754490cfd302264adc0d382408ac30c84077814702861a7c36486a10b7a248492a8ac7163a2c8c33685e70c4a2c7c29d8561164d25ee4bd90fc924301cc350892113e348548c84921828e01cc2e0867f0d0e20f60f790fc8e77372c9a48dcb107a399a2e0c69f0cfe1a1c36486a10cb217c42fa90fd0b3619b2077c5c1064e01cc0a3869f0d9203bc2de86710df3175464340ef864e0c74039867f0d0e1be439d85c1064e0bb4039814702861b2407789211476318c338866d0bce189462f8c670a761582077c327063a1b24350865917020eac33885e701de2df2490c67f0d0e4d2a39dc327063a01cc34f867f0d0e1cea2e0c327063a01cc34f867f0d0e170439dcc5d26962dea2e0c327063a01cc33f86870b821be6623934b16e517060a182ed0b9e192c34f84e509021be47e08fd31dee3e3c2fa80510b0208d42e046f9864e0c7417680730d42042408992b70dde2dd4263925a8ddf19fc343897b062517067d283dd1bdd1586353867f0d0e3a2488b880706961d0c18781e10b15052626f8ae881df14ec2b0873b221503660a48a6680e7051c1be83670b8219fc34280730226041c2558921095901ce0a386c906fa27c403986250cda1a7c0a1836d16de17d40fe85eb031a03640848fc11eae37bc0568b3a81b315e406c8f531bae39c47aa83dd1e0a16847a640d98af207f41a586a101de37ac741802d26921cb405886f50dee447c377933f063a47f406c40ef828602b422286511b9a1d743ac86f922f21df4396863d1b8203bc0a94b6f9fa63d7c7e38113015a37dc10e8b3b8e5a48146e649f18d3e16f459d8923063a27c259dc6830cfe0a4414a85b293e317242ea8bc692f71a7c2fa81f30bd524860c68499094a4d4a1b2c67f0d0a27c2039c14706fa0d2c0a191170286051c1be836d0d061b2446e810902260a341b28291052a182c7a18f251bf63a447e58f63040e0c040538b6f00e62f7246ec2951fad17162dd85ea8b83051c1be834b02861b242e28fc11eae17042de88dd0cda189488b81870d422c9c67680d31259237634f85f50bd602b42e281430d4206340c38921124a237422e8b22924b15e40fe867f0d0e0bec0f98f1b062607a408387f11bde1bd439645c18b8a051c0a186c90ce217047e945c5831a13222e0c67f0d0e12fc59d818711ba17040f991cd0625170649285c50b820d1225fc69f0d422c742e78b22828f050c0a384bf1ef637c4084828712f537c66f88143028e12fc7bd82ed0cfe1a1c0848113256e0a141899314907b1cb4058883d01e14c5634f8bcd0ba24d145ef52b79f8e3bf46fb916187ba0fa48b08faca3930f747d64df18286051c25f8f7b0226) (q (ReplayFast.packedGroup 6 0x488c4e5473b876e0e4c21c46f9804a0eda377c4ed09de329a376c62121c11b8e34786990b611b5e0f9823e8d7b40342ad90168cbf187c52345d78c3e15ba2e7c1c1235d17069268e8e8ac3175493944bf89d213944894345868a138c26f88d8868b236c2768c00845b24ec2748d58829310f421c83a507fa2fca077c8eb09d2138c63440738d3e40da01cc1c104f500ce0a180cf0d4201cc01c82ed01de0c74193814900660d1436b84bf045a2e7c51b9190845b1a7c25f8b990b9e3e4425f822d172d0d1634f86830cfe1b246238fcd19c62e4c1bf8a37069633a467685cf0d4a0b5488b930b19ca189467381f3030b16ec38286088067052401c80ef06520c9c18e82ed00e6050c0698033030a089626f8c58830b050c039803905da03bc18e83290292034c019818509be2e920c2c1490ac201cc51b814300720bb4077831d0652034c0198185125224b41a286a523a50616039837f06c605242b082c1146e0d2c0a1803905da03bc18e832901a600cc06a8299019e05840ad806d024217041128eb5030a3bd2112c67f0d0e089489683128b832a3432f8c0e830b02ac19483270d3e061435e864d0b9e34fc60686d31c6a299a0c2cefd046e372c27281848ac301cc1bf834b028600e417680ef063a0ca40a480d30066033c364899b11120d8c0b0815b136227dc371812114ce1a9477a87750ede1dcc3d4881d0f1a1b04369864d13e500ce0678f910ac200cc44086ed133d15867c884bf084b13945d84149807203bc194832700e6033c1c18149253a2714069842502c2220a0a4c073019e0e0c01c80ef064e050c176831d02924cf40b08c4701a6034406a869f18ba0ca42ea83ab0ac217047cb8ec31e9202a47c782350992377c28c81859e2a06122e0c16100921a7c35083b3076e35ac0128f808ac33b9475a8ef71dea3bb405684c900964d3428c8eef15c60f74733810b1b9505261c1869f0d923e440a485d70b8219c477e8ee51dea194c37c41498d4246442728b7881df01cc0778149070631947c88c7e884b1a842b08658829303bc01c82ed00e605246758c55084a1b5e01992b4884b3e446828a371a424d1c116c45d1f8e08cc77a4149853203bc01c82ed00e6033c33f80d3084a05241128231022a08b436b8c6502c2056c1bf82c100da04846e4834b151e3db4608865f84de281c533422d819e08c408a811f0466089434f86830cfe1a1c3508f9121fa127c24e85b7045a058413b80491f0200941db89090d3e197c45a8a371dd6367a32fc3ab16763aa47f8422d969a250c4a985c31df5052601c82ed02863bdc21281fd01a603540778073019e197c0ad86d7045a052232fcef51d6a02ac0fe865f05f60cbc3b5872f09ca061232fc149175a372432f41499d6a07f47c881490cbe042c24e8dcb1df205a4184465f822a399c11583011db9109601c80d305da01cc0a180cf084a197c7c886ef0636234c3768bc28ddf3e4444a8a0b0ddb05843718eb51dee3bd428f8ef922aa2372371c69f0d4245ea32fc9f506362eb2212c03905da01cc019819d89be34b2019c2fb019e03ec08a819d00c6455475a8ef51cce01147068eed084a00ca2b0c0fb09eb455408a40ef80e600e407784f505da3ad41b882871dd113d60778073019e00e419284f50cfe1a1c2e089f5044a0a1c187422d819e1b5c25f889481df13d401c832505da01cc1168561028603bc067869f0b8233ac69e86d713ea05841d580490cbe051c1ee86e306ea3b0c2c08ec68dc71a7c7a485811e99197e33f8687021640d22e0c67f0d0e43f407d8115044e06722b0cee506ea3ad227ac03906320db403986a1175a46447c8814989ca2f0a01cc6a100722c9403986a11f22052225fc67f0d0e43f407d822b0229052659f86a1221903be7ab83751da100e60398143007203bc350838315ce158434f8b1d0baa12fc1ba81491da112fe350869f163a17541c18ae70ac23d5c0a4c4c90a6613c439d40ef80e600e41c180cf0d3e1b2435080ef15da0cac190822d13162b3407d85d7023219c42638b4708ba2cda077c0730072050c2ea8383019e1a7c36486a101de196407d8115033a45542e08efd02c20a04719887d1dad03be1c186c90d4205243388f5f1dae3f1c7e98375098e03bc579414987061a842eb919109ea052425f822c89eb0e0c35086c90cda179c31284f515822bbc29d8af70d563a2488b880705fa4b4a27ac6250ac2445c27a45d78cfe1a1c87e80fb045e045227ac6a1232d12fe19086a1097e2b4c19086a115d2248a25fc67f0d0e25ea116cecd06ea3d4a01cc073019e1a8425f836d064200e408f81150dda08b426380fb09ca446a116c4bf06421a84563869f163a01cc0678039023e0db419584f50cfe1a1c26485d50a66175c18781f3045a371448445d789e21a840a1834b0e7500e61b6832b09ea050c34f867f0d0e1a84030822b046208dc01c90fd06261e6458e403986420db40a1869f0d4246445668841107e17541d58fd31e423b5c77e8f970216064c01c83b71d1a0e1405886e320f913d633f86870d42261432c828521f912fe03981430d3e1a84377853309ea12fc5fb8aed15d622c44bf86590bae197c77d48b18a661a84575869f15da08dc2ea8efa907b22c427588b28cbf1a7c33f86870d0a43f45a285a10be112fe29986a115ce2c6c1bf84bf0696) (ReplayFast.packedGroup 6 0x18ec8078c09051e40445658ba4981330240fe900f0122408c7008dff204a15f46068113008a407c083900706023bec1ef873d2032435485a91ff07221adc71284850d2e1a6407880af1e61303680b809120460fac31d4c098122408c089901f07d62ec688990169597065c04890230416041c803830103ca1cf414a8717202a06ce1b787c2812306cc80c8acb012240525d2c289202506ce0d9900f104308bc76f880d803e018a0d9d187201a20340fe81b3202a424439e871721aa08dc809836f05fa041c8038095203e40540b8832f097a03ca406c1b3202a018c083801f1dce401c7938171204a3d0c1e34091985a403c0488c248c5f203407945fd97fa406a283c3ef099b0f241c89016812b05c41b781131fc6029404a821d201e462404c876106be0acc145901100d2462c3178c0c855b097c1564091a30e40340fe909122d61d743a087950e7a1c6439c8a55046e404c1b78c09204a02441c6c28f202102466049025230e40342de82611ba20ab415585f70c96023c04880ad1042407423590c30c92195428c90210af21fb428383c30fae13341c685fc836706cc80c8acb981239aa0d9c28d2022461c80681b3046e404c0c981fd03c22b2c0f2873914aa37442fb8295174a40920d9c28d2022461c80681932226018c08390170052401c14383010402404c13c81e504c21ce437381b3075625aa565d00f06022ec20f5c28d2029004e8128651088a02b42bc84851596401c02a8171001e403c14585a7202238c438f86390bf237b480d400f82e20154181800f2362022c8b5801303d5003e006800f1d6d0d4e32880ad05220a34807901117ca2f8c806887b21ba0d4a565c3c515953d9603481971db21eec80681fd041246147f14df9a04a113c225901920360f14871854f1bf10a76225829c9ec7192c328846b203934e6242848f1a713d561f2901e9e87121478a8efb0afa408c8c38f5d20193c5639e90d5060203ca77dc30103d12b5e0fe918515ad3b9e0218ad69dbf16841e44a7187ba0f8480e8527203d1f160b387808f7f01a48d8430b86163f8c3e2901f0f7e0f8480c475b8eb640923dfc0fb079a03ec18587c5023e29c480e901f1fc63b7c812844b0f7e406a76fc5991d7b0fdc8114a718122110421f8443088a406480d9021204a29c41448b5520251f161858fe301f61f1480e844120323aa68ff8e9187d2405a3e2c30b1fc6024407d87c5203211345fbd20120411f1617d8e011bfe47fc1e683c7202e15e435c887900620c1c807820d0f890c2e085830a8f7f03ec3df902117ee016c07d8e852402047a742c10907c2407a3dfc44d17ed0c2e07d8e011bfe041c3df9015060a0c2c5da9019089e39aa5dac879078d1efe08f900b01f603dc17d8097203e0dc44089019089e4094149828f0512403c8089013032e081c049c7bf0126050409c9008902320447598bb49bbb1f1c6ee4e7582ca042c8034df19be24082735c295204939263958e3586ea060a6f8c48f0912401c6adc10b203d34e607f90069a0b4044806901304f2098410b896e99cf0f4c80b9113045e329e1ef902298ff42c480d4c69852a4052606c293204930264108107200e30248098c0d201e30b61178c258226407c8898c0f87a6405a606c44f17c6161c18081e90e7a1d0486a87951dbe03c2604c8d7202e044c1e9901e90432ec4246863a8eb70a4c807474d850a403a31dc113203d0d4e13081ff055d0ac62fc80691ba209843a68a550e461d6c410863b06a60ac25fbc70520312fce143901297df01a47734ae382d205948108ae3200d00060f484590fe2000488e4bed97c6161c227862503c20ef48c390230b6a21b41ef901f0226042c805900701520594180845897c7082c0ff820920462f8c8064be587b6408c1ee8be3a30e3f8a5ebc42724c92de6054816916f12f3e2338427202d2ec60839006902715f4105887b0e821c8c40985f7174b17e4871901a9027204c227844b2032406c1cc86250b7a07841e383c91c06153c89f4b798afa082c5bc8b6980d22da25bcc7bb032e2da6146901096cf12943824b5b8166401a5aac599204616b4807820b0af20a541478645202a404443d916b0eba430c80e86531c912d369479006967f05dc0b28163200e2cee804816122452c9e148901495ef0984579c28b20212bae148900e95d30acc1ba900a95c712749004ad784024032565c445078e0f2424284a5093e15e4810901f0d9e05d431e8d350e321f8a560c587070e113c1e14597890a12947be902108d61144367817524dd16462cb859095732ae47fa83dd20f12ae61e883d71ffd2a367d98b4a80731874161803894d72fbc616834d17ad296e5e78c8b069a3092527ca4f16f60d5c5f64a4f86a20d3c5b34a4d97de0d441a78b68947b28f451f8a4f06ae29aa51eca3d149a0d3452d4a47a5622f8a51dc321179d281e62a88f501a62bd2253c4a70d3926c69648ab8933f0dc44e64985803e0f224bfc0b122d925f67358fc092f703ec2644943a3e2262a496cfdf1f5a161c7904047808e03a2491c04b0d3e2f92475c69f16a9237602780e891b7121428c84c891b323642be857f1f612366792857b1e2122d60748dbc9163012c9a6488987260eda43ec6411d09086610c903d04463f9210cc21904363fa241fc4e509d2221a3d4cba318120d3462b479992fe))) (q (ReplayFast.packedGroup 6 0x3141a4801b03be4054048900b06e6204c14c813b201a089c1bd89ac800b006c00281fd04121482002c81302da030c8048067004605bc8108451000a3f8c07c90191832204c5f79011051a3c8c80a40f99026161c76c8bed201900160b6805701864024033881b228203e480c80051e3903e601180f9078d05be011816f089e1ff480c416f80ae204c0b680c32012019c06380c50046206c8a0816f202a05b4061900900ce008c3fe90190b0e3c8a0b7c28d2022065c78e859d203105b60619009018e0314011816f02c605b4810900b202a0a5404890251fc6167474290188b3b38046ff863b094a408c2ce83ce9597106480d4ac3841a3f8a302c16d0046065c19a8bef10f6111c39c901b14aa10642fb824e894f0f3c30284a68b5f169c2d7869c8b57408c114900c8b4b16942d546058c0a10622a9c2e12496154a0bec057014e083417e870f22d61efc0b381712016401c084801587e6407a008d00f0326406478e873d0e8245ac8a090d50f2a00446f8900f2032064c78e873d21aa45ac22780570122402c28a901d014e005480f810b1cea401c8d8830102f900561ec90188023113c2c380570122402c56083c3202e004400a80451586408428a901d014e0f6440d8e75203d2b0e048900b02d23c3c8d890070152042c0319013203e08dc65348638122402c11b8515204205a4144902508a2018c00f88d7202e461c80686670af20a1480781931586406423583c71dce0a1c28c848503ce405439e86cf10c52b0e28a902115ae0f4c78e901f0e82042c3ca9007091e2b024cfc2892049259e144858720491af68c382132019145607990190122402c35e901f1cea149c2358515230e199c8069013042602448058667202602a432e9025089e461c806864b00b2259c807828b202201a4130887292cf199c809865d204a461c4b3900c8a2b1af480f852708d603cc80c80912016408c28a90250af62b0c8098285050e0afc15e900f0b6a4054107899e9587408c28a86bd203e149c23591a90c360a6433545158d7a407c2938091201639d4079901905260a3c80790110a2a08142bf887b090a127478a90068d7b03cc80c8ca701e6406435e901311ae303a35ed187201a03cc80c8091201602a435e911303fa08bc807837512ce409414a865d202a11ac0b390910a322dc439e49678122402c1ba819301523c7439e916b0e2a1d743e382b320223d8c1468519202a059c0c146bda32603ce048900b01e6008c00f83910732259c81181232026160c35e8119203e0dd4252881101fd160e00f812320260e6480d806b0722405c80e843f1eaa024480580a91b8a39d42cc85a1204a403c32880570f020dd4103858292cf03cc1c8901712ce0f9c80e496781e60e641cd8391004602448058e011bfe1af480f8967200e202c25280ff102237641b883052029259e07983910732259c35ec52723524c6423540f3879203cc80785a103e2408c889918505160a1496786bd1a0928fe181862e840b0814105900d02f2404a079c09120160f1c252900702ca12141e48579101a409414a9015060603cc14787212022265e8a08f46901b0244805900702ca2b5c7a140ab9e4e408a053c0a7015620324b3c09101d60462437c44d20321144224902520360e6479346618cc211aa409c0a9014a203680580911fc51f8e325846a8f8f098443747bb814a395210fc21f20251dee227845108964064810932b20351dae17f90148ed3370c0348af28ebf193c159472fa3fe405a38bc7bb000b1e04002911c8c770a3414882872022403c40990128a43018c7f14477860e1a743e380c708ed133e11783db2045052e0a5901504022baa0a5c14b203a02448058165088202ac17f83710a4218ec8bc872f099d18ee048900b02ca01648a3800d02591486048900b0156059438a84cf8a42060a1dfc2ff032608040f2873d22d643548d8817d801a451a0a5c2ff0122402c0b2814b201e064c10081e50e7a43540798485091e2fda0a5c2ff0122402c1b8834b01d6133c80b911303fa08ac117901306f6052c1df908515ee28fa0a5c0a906e2059412f814b0ebe1c540c184e902f90efe81181fd05fe0dc431d83bf16f617442ea8075065e1c5c3af43bf815207f41b8816503e62bcc02c826115860efc532463b834e15c430c842f08d1133e17f809120160dc41a581a701d60e9431d8a99210a133c117828520260dec10987690aea188457b89668ed3404c10981a70f320a2c13c463b81220a14809837b0426265c11784cf87aa408a04ac2ff200d02460489023012a406408983df203d086e1429012812b02540fe80912046086c0d9d18520190256083863b052240540489023200e02548108113203e0a1480984cf05fe06ca267c63b052640941429013052240543b5875d0ed2447c0b882ff06de3734079901d090a049a04ac63b0522405480381711596409436784cf04560254809876905fe0dbc3bd835e899f2b2c26785790f8720341e440958c760a4480a8091204608ac80982ff06de02543e1901e899f18ec1489015200e05c40489023204a1b3c22887e30456404c17f836f0c9e0d7c267863c8fc7409431d8291202a401c0b88113203e122c228863b05224054367809120460a1414590130c9e18f43f187191a6a142c80e85192226119c8c286bd1d2a3412565c2930c77) (q (ReplayFast.packedGroup 6 0x244805837503061cac14c80fd0f02015c42e900f05220dea07ec06910be4044146837a81f30f646ad40f58122402c2918d5a81e30ef414290130d7a03b680c8091201603c48078be50b0e4034756916b0eba03b2078c091201619442208059014e133c07887610216401c0b28375103620bc8e5882881e3024480580ed86ea3732064c1692015031e8038171169902e6406900e815f0a248119013015e407c4098295051e0a4c80a9011201e0bf41b782070e1e45ac3ae82ab04c240348c38fe307da0f8480b9019016b0e4479340af8cba11ac80988130a4e14b4810900b10de05a4149900f00ae081c14a828f202a404417e83150f7d02865ad8fe2812b199480b40719fc601c4045c3e3203101c67f180a3201601c4803881320260a148078211051240942be8287202a023c51f848507de1cba038c10907ee407a033c13f20110016002900700ce4064038844f089a11048129021203a42cc805829305120a548079013202a14543758fe280e301c404a900f00ce40640029007015e02848128587001e4054143828d202640445f1835310f640743a087951c522b0404540af80e2025480780672032001480380af011e204c80980b505120a0c07a902520221c842c38996814301c404a900f000a401c0578295051e40548088171060626ca038c48500e2145c810409580e24084145901100d20a148098813000a401c02a8291202a05c43c0872b015e025480583731bc205c424286cd0a1d0256002900700e240840339019012a12142468e2d203d02561429013102600148038291202a05c4145901100d20252045d01b2162405a038c071201e0a440454095815e3782045c071201e025480a8067203202bc0029007011602848bc8071201e05cc02a87bf15e501c605c901300ce406406390250b0e019c80c8005200e02bc14182872022405418180710141031e5d280b9800a401c0b980672032123c0578813017240946f08069071902e64098005200e05cc0339019091e02662c38be3002f1e4c00b83c2812b204c10d4067812a001480380ab01723f8c04c8125012a001480380550b5a1684142828b204a408c80990110522193c4098221202a05c40338e31069a03163b082b28173025400290070ed6001480380912016059404c8125017215e414381f1051a404c807901110263d9204cc095000a401c3b5812500460a3414a8098816b00148038287202a0a14181900e81570c048074095800a401c011801b078e0f242428579012a3f8c048900b00c605940fe81f10c5e403a04ac0952026008c1e38475090a0f240029007015e02ac24c902102e603d486a88130af200148038e011bfe449c80785af0b5a0324812900908a205aa055c0952026204c01183c90af20f1c80f80ab21aa449c80785a11d7902ae0029007015e12140784095800a401c0578023050a0a1c141900f202a40441e383c9090a15e41538071a1da3d1a033c067202601c43a6408b800a0252038c005200e0c0c0cb8067202605c40348055015e008c03887470efe46c412783610c6a267a033c005200e05c40348055015e008c045901b00ce403c18180710efe46c41ad843f0892402c0b7901c80cf37fc70080672012032406585af0249022e0339009019603240118e011bfe022c80785af0791022e002900702e202bc0118197060601c43a3824f0bee438a038d17922d603d43ef8f4680cf0014803834b048601540118121018e403c0cb80672036438c2fb87db00e2082c05580c480cf02bc002900702e2019c0998069018e403c18180ed2042065c02a802301f20f3c242808b016a100c26d40f98af20a747a390250e7a2d548f4835b2015031e0348005200e05c402a82430242031c718871f0526409407c85790b4e16846f690232036193c2fc863881f300148038171015e008c1e7848505fe022a063c293018b4094228844b2042406c37f8ded0d321282033c005200e05c4121806900aa008c393812d00ce403c1e48293004602666fc83c680cf1ca404c874b0e4a45ac0cb83030f5e079414d8710800b02bc0118e011bfe030c06280c72012019c0b68005204a0a2414a828f0526404c80a9011201e204c19a805701f203f480c87e52042129c80d84d708921b9207ec005204a0a248098293201e081c14a9015051e40440bd8005204a0a4c80780570186402414a9015051e404419a81970512404c409816d00ce008c39c916b14aa46c412784470bee2b2a07cc005204a0a4c807828f20220a248098813052a40540619009018e03147008dff0af2168c2c890192046082c3024005800a404c1438283050a4054808900f01f21ce407e857905fa3d1a07ec0f90e7200148098285201e0a1c80a82832022049480c82fd0f5503e60619009000a404c14390150506404419a8285201e065c0118a55049e17dc2fc8aca800b031c0628023004238046ff8005201e03e480c81df0b5e0f3c07e81fa83bf03e480c8005201e008c0f883c881f3001480780f91fc6087402980c320120a4480a828b20220cd4409816d00ce113c40d876103be0dbc409813b0ebe16aa0efc0c3201200148078291202a0a2c808833502da204c03380f91fc6014c227812d23d2031410e834905320dbc1ae8195135a1b3c80e837b02df42cc81040f981864024002900f052240541459011066a) (ReplayFast.packedGroup 6 0x1de008902300ee0a148078093050640440cb8667015e409403882c904be029c39c8a551552406c5fe85931bd9029e00680a71fc5024e00890230cce11ac5f080af204a0a0c8088e0f083601c40cb828701264054214842f2036405c22585f9071210243cf87a322d61d2c38f8f47049e0d5c31f409385064044143901506da00347f180051bfe3a6409b820d01e101de3a680112046024c3339019001a3f8c03b901b014603161eb90168147109c2344077a032004404990230cce00347f18077014602e6805800d1fc60f84235852d203d01de0358011012602bc8129019089e408c3338071001a3f8c002807707c211ac80f8a710a5a4084805816908b2005c17d8d38814f083443d4093a03a4064048c00d07ba3f8a03bc00d158501c6142900f00e2259c80c40718022408c2bc8071203a199c70790b517fa1e6c21d401d8af20072038c579001a3f8c00ec3e9099900463a680110afa267a008c00d1fc6088c14490250b7a00340088285201e16d4141901100e20a1c034887b202a45ac0068fe307de0fdc80b901f0fee1dec70b9020802300347f1808b001a141c7f1400d803a4064008800d00ee408a00ec01d204a0a248098011001a408c048900b05260a3c14a900f202240541058197012615e40f3916b0eba3d3c0d9409380221f0a00ec00d2046004400e85790af61f0c80c408f84c20aba00ec00d2046007480c801100ef444c1ea9016803b0034811801d043e00740069023050a0814807401d803a403c10d801d201e0244805807720420a4480a816706e6145480e8445001a408c32782990c4a004480e866f105e20b40ca4077801a408c327809120162c9c22886cf00ea18f43be8758803b00348118091201603cc810816900ee405404790131026193c00e8074811f03cc8108077202a1b3c048900b02d21144141901110f62fbc39e8741014e1c64391901d0c7a1b7432585f908d6406c28c85a90e0901de228800d204602448058b7917e5007602b80050eba1d648b589b703ce3ab480d8191201a0e640218026802300348118091201607f40089013046208ac806900f003a023c053901d051240942be8ead0e7a47a4143901505fa0dc41af86cf0249007600890130456403c0fe800d204602448058289050e0a0c8129015202215f40b38bef088a1144092901c802307f400690230122402c4098011203a0074049902500ee089c80780570afa0dd409680f30ebe40843ae876108a245ac4df881a80ef00348118093204a193c008901d10260a640fe80912016403403b900f05160a440f8837b202209e41ba812d00d209843ea883910e618cc5324077801a408c32788130122402c2be819303ce01dc8b582610eba404403a81ea812702448058295202a059c1b98293201e0a3c808819703fa001417e8092803b204c0fe80912016001480c80c5003a02e48128293051e0a548079011202a21ec1b981670e7a1c540c08141027203c609e900881730074008901d03fa003481180912016193c28a902102d202e4895816a803b406406285190039031600690230afe15ec3ad401da032004480e81fd001a031400e806910da4044076c28b051e16d2062c44d02490076048900b003a405402c88130f8a1d643f180b8803b0164409800d204602448058b69052a4094327844f01721d643c081690a264082008c1fd001a408c048900b06ea03b48038165003a003481186531026024480580110306031439940118122402c28f801081db0034811810b07e2407a05cc81301222ba200ec3db203100460799020801b024480580f5200e01540b2801d203a029c00881fd046e08bc11a9013201e40341ba83011e961cf48b5914121aa1c543ae914702d60acc00684571035004600e901d014e024480580f5200e059402a8011202602e481280ed203216647938bfd0b06406c8108e230a3e3922076c01d203a0f445d840b98022404c00e901d0172406407683d9203d03b680c801d203a03c48078be301d90046048900b003a407405380f5200e059402a8289204a11140bc8063201a007c08c801120323b7c07e4011803a407407a9007077a03c40a58010803b05b42de80af204a03d48038091201614548108451230e40340b280551026007407c822f01fb403c1808f4b077e45ac80a8b69236103e62de80af204a02e607a8063003e0f1c76f80b8803b204c2de80af204a03d4803809120161454810845102ca4064099848f003a01143c8901715820e1c80783c3045e15e43b482fb03f503d66ad85bd01ea4074057902501f214548108451025a461c80684850122402c28e80fd0246404c109816b0e661cac3b087b50f8e142c80886cf03d5048e4318985024503f607a901d01fa40620b6d013046e218c33385f282d7204c71a41338b7a02bc8129187201a018c0fe822f002104b6048900b02d2049628a902081eb02448058b3f01ea404c46b901701f2049424f8f54824b03d480988d7202e0f4480c40f9824a407404880f9203204b407a901311ae0f4480b412da016058c59d412581f24064085901f01fb16f48c380af201a409407e90130426339c00840fd91ae464a07cc00501fe042c80f8091201603cc810816901f2407440883cd06ea218c80940f981ea404c46b83e5202d03d607a8091014e114c07c9019021603cc81085350886)))) (q (q (ReplayFast.packedGroup 6 0x4ce1078218824f3bac09385d50b923652093ceeb024e367a096c219041a08047f341278ab23bac2494125802617549264123804a0974147889681fb0ae433640f99cb2157a07ac61d038648aa079c6c3181503c698082f6819329bc42c40c785ae039417b40678d521a9c35586a50d4635646978bbd1ad2019c59a80fb098e0ca450181f3214e12b4994830d078a4b24055c06101720a1c11c40678d4a1a8c3548d2f0d562ef43538d6900ce03ec26380af03e607dc42c80ab08e60f1425640ab817202aa062c551078a16c205cc04d0086046a055c02701ba42ea033c6a50d4e35a43558bbd0d5234bc351854701562cd407d84c701720f1442c81d300cd02e616b84ad0d26105442c40af85ae4ca2055c6a50652280c35286a71ad21aac5de81f30d5234bc35185470bca48dc05592c9039608f4022857281571a943548d2f0d564ca45de40a78c460a02051c393083102862758cb8813313cc6a540979aaa34ac6b940958d1a1a6c18840938d3e39ea048c3c10b1d022e55c83e91ff501de2a785490bd501c62df853b1ced01ae2f4839680cf06fc94f40298c4215d200ec3a507fa24ba00bc2452489005606d8d6a802717542b240118c4647aa007c6990d160c3a006c621038a107a003c42d24c9001630a88f68003001c002901d000240640068ea91fc5001e0038005203a000480c800d1fc6003c80381732042126400a400f800a40740009019001a3f8c24f8014800f001480e800d1fc63a4400090190722001c8088005203a000480c801107920a341e39015051e004a003c005203a001c0009019002201c4807800d1fc60824409801d17dd0016003800120320044038900f001a3f8c1048813000a02bc1479011001e2fbc2bc8506801f00140009019052a005a002c001203200347f1801100e2403c1048813000a15e485a90170062003c3e9879e801f000480c80050af20f241c2800f203640940358017051a40442fc80292046001c7008dff0812106c3318468800b003c80d9025000240640358017051a40442fc8071201e065c0038011001a3f8c104800510f61ce43a08a5524361c8c12786390662192c234841b081604a4033406b801e406c0358077002201c48078813001e406c035800d1fc6014c0038001203208242bc90b5202e00c48874077800e0044038900f001a3f8c104881300a61c5a014c00f203601ac81280012032001c0088071201e00347f182091026014c327857d0c76405400b8e4b136e11641a887590ebd005e80a817102ea059c803902120161294093400f800240645fe857900e2000480c80110532409400b8297202a0e64003900f001a3f8c40980051c0237fc38290d7090a003c80384a3093e38dc80f802700523af400b90150002406438280070022204c038900f090a003c80384a520421b3c0ba8399001a3f8c1048053221e1bec41a87190b2d005e00090190732001c0068fe3002201c48078813051a40441e38bfd0af2024c7b2901707da407c24f932b200e05cc81040078002406400b8007204a112c2fe40078002406400b90250896406c0088071201e204c0068fe30412001c0639015051a37e43824017802201c48078813001a3f8c1048007018e31a2003c001203200347f18005061603fc24f84a5203e40842218451203a40941fb80ae80030014000809700ee005c242830b01fd00060068fe3000a0f8480f8001000e0bec045900701fe127408480c92041022e00380710155001e038900f01224074045800d1fc6004410481e90fe21bd43a087950002204c1f0901f00be001c57183c320161214084900702e638b4810400180e2403c048901d011600440068fe30412204c0028077002e121407f82fb0001022e2c38094802f005c223844d2036022c8104017812240740088071201e00347f182091026005c04c80958afe02bc812408b812240740068fe307ae29c45e74077802201c4807800d014101c60068fe300e2407403b83dd203101de038901d001a3f8c03b88611d2101de038901d001a3f8c1fa902280e30a2c8088293204a0044409800d1fc601c481182210c9e01dc80687d50bee17e480d8bd7011501de03880772045022e1f7901680ef066c0068fe3000a0fbc80b8051004e0e440454071851640440348291202a0a4c8128011001a3f8c7008dff00e240642d08aa107922ff41ce901b089617e403b82291ec20bec9738307200e05c48c54077a022204c0068fe3201a08541b7833a80e3025463f8291202a0a2c8088293204a004440982990bf201c40fe822906de2c82038c28b20220a4c81285f9012a01dc2278291202a00444098299001a3f8c02980710146403459082b106e6192c05c40a3833601442b690bb1ec1025600680c51fc501de149828b05224054008800d1fc6167c2ca81f103f207d403b901b018a024e051909317ad01de812844f202201a414c800d1fc60ff42fc860f00e226941eb901700ee403413c826112e501de409800d1fc6014c0028e011bfe01442b68ddd03b6076416c825f13720dbc1aa912880e3003410e8fe28023404c3a68011203a404c0068fe300e240441448287204a4054222817c80e30a0c8094011a02601c40089023001a3f8c7008dff0cce0a0c2359011050a403c0cb807703fa08cc0f3900d0fe200bc37a88a3201614b480f83ed0129) (q (ReplayFast.packedGroup 6 0x1dee32284d8892307cc35c876b0b7a12423a3c4ed23a9124635082d7018e0c3c5e0874688e311c435c877b09fe1a64248437b8baa0dea201c40316791df674f8c62801f11b427b84bb0d72124434c800f06260d2c07592c289231a9435c81a30b660ef431284910a063b12055c4c701551d165e081a286f7176c3a2894909c63572099c36703f204cc1bd41678d7207cc3b586a1018e059a3bdc4ff08e20c3c189834b01d64b523bbc4ed09be24c2099c6b9050e0a24099476b85c6413a397cc8321ee1cba3a2c7450ed6062c1b3837e8ed7176c87b8769a2062d1a3a2c7450bb64c223b3c4e709ca32923afcfbf16391d6e8d988ba8e9f45345a5474d990a305464547478cea068c43c9052818f071c06347458bb635ea3a0c4bf09da24f239ec2d721e61ec466b473399061cbe1938b428e57118c31f8011243e3b02394cb5705b2335c0db81c70d421b1406080dd17891c9e957831d02b119be1638ab50cde186c23347258c36118c3c6440d8c361032391c18902c23b6c41b92a48e3f18a438cc2451f79064612281908e2f0b0487f46d18c521b4213cc18b04f11c560c4815b225a0462388c3211d651bfe0c4816102b6455489681168c07305c2b1c0e3031237940ad41db8092076a211ce3704b9091e29e87750eee1e0c12387450ac63dbc2118602854f0a9c760469781fe046a250c085245d08ae34b869b0941079e11581e700f51bee35080f28df3069c72246eb85a214f4122816a8dcb038c6b546e38d420b5c5da46dd8c4601fc13f46d18de2453c32b46cf8d3e0922366c0dd1d151af612a813e859b150c16646a3875639a2347c1ff1b9d1a3630d8a728cf709148b74665a15a16e2326c46d090518fe03f80a68bb3189c32a45bf8a7616fc2ae45cd8c7e17342ec8d968c7f284c2e18a188c7b0834837463b8d321a3c2db82930dc518e61d481248c6b15340cd85708c67044c2994535932a355c29a8327250118be326865320b514d694a85351651183694d8fd28c0b0a441be45df8bbe175479d85e1142117fe6c684c31a0517f630f8ece8bef139497b45af9aa2137c67f40438086436223bc0fb08ed0a9635d84ad1d961a4c34d83a085370a6c1528aba86c31aa41b045958b2a24621d0d2e7074116ae2d585af18ca0c8c4e245af86420c7c4fa45ab93362eb41958b748b532dcc19589988b4f1ae416b83108b4711c4624459f8b3e2f344d0832b16f5167e2cf8a13063e32222cfc3230642272a2cec59d0b3e22fc19188f48b3f0c7c19588d28b3b220444a83211105165e1cf92268b2b23f42778caa8b2746546224591896e13044f7458b944225dc15089d28b073d1446e8574883f185c0e2841f0a92452a125c197049515fe0e082f88afb36146c3457b851a0c3a2abd0cb1c0514d65a084ff1635148e6988d7e8a4344c44ee92968a3f06bc16a4515a35613b48f6450fa11e193c82b450b85f207048c2420d841e0832283c46309ad136e883802321a1136634786990b65135e21c8f1f0869133e03f8623251513362f3866a894f095c2ab8c8c89432ed42dd449b89620462249c035230246f21aec1c5058632dc1ae8971050103a6011801f01d10abe35d82ae891b17544e544598baa31aa1e4c3c91d95115e5c2832313a91046872841109590abe2568095812a0a44157409ba592026a226c0510fa111068f388ac838706d40e18026885b43a446e409b8d7644e44d8402b813600aa214cc4115f902de04f80b6864b284c6448325169110564e08327130110362318670881728b45c74403864e31f21e7c1c5248d0f0e6438fb7168d0efe5278a5a873b2d1c8b88d9e872f0d3c533438d8d321a3c145828f0b650dce23884ff09210d8635586a5175d0d7e6ab8d7484171ab4105429d83ce0a721aec61923b501ee2ac807a85571a0c15540678a32019a062c6b701890d6e04684d886ab1adc91b41578c3a055a0a8c15101790d4e3088e08869b1b0c34486910c9216dc87192b886930b8c989433b888a4c6a18ac6a514bd0c2e2ea917c8607450c99142ef80aa05c440d42b1813e3b8a157c68d1ea1022e0458ab907c20f641e98ff28117022c15783ed07ca3fe2157d07107e63fc2045c08b20e50aae34586990d2241da153c29908a6196a14ec22b00dd06960fb81a4852f126c5884279a2662942127ce6f0d8104ae382812a84630624299422b8c463a62113c53b16c9022e045908284470a441458342843f014437c81dc84370ecc92483b68433157c3b3820084272acc4e7898f06562bc2108cf0304222e041938bde84230c6418e8c9a841f083c6d586311b61083e314862d1b4d08366d78db70c4e36d2064c0c9253d082e2a186310b15081e314874f1d1d0816306828f0c1101c6316807080d301a48a94201859e0bba0fdd139062107d60cb86d083d70d2c278878883cf185474c41df81f6444405c92c9260d0766879885901ca10320d9c1af21561d9433d855e8267003c2d9412d826604b20cac3ab075232aa0c9cd2109ca36320c8c6292605060e05288a306ea4d020c0c215115505f62248df482f7091494b40c18182455a0b7c1ef06ce46d20b6c4bd0782479487d416b8bfe38fc19c416785ae489c75c40bd817a04e20a5c327168102ae35b81f321fa46d407d869b0d2a1a1c34c84ad078a02ac999413da4b6456a09bcd571b21) (ReplayFast.packedGroup 6 0x1f9630c911110221e4620c85068d7f1f9401c45d7863a2c8a248c4ed110100e600780390baa176c5e58885007217542ed8d0d0bbe176c2ea84e51af60aec87f40398d7e00e222cc4bd0986338a1c6ca3b191500e622c85d50fc6003c2de8039071a228a01cc00f0b7a224c5bd832700722b3222cc5d50bae11643c8849110c61e24439486389220c84416c4ed11d91e460078b9909ca2efc41687898d42305c07191af0d2a1c8a22cc5d70bc2175422c92eb05b21e74465872593ce13b444744598baa1e442f0800f0b7a19bc4f3878908b2218c27283570ee6281439284eb13b519be33791de90c725bc507801708b11e460078b991106224a2ebc5d5001e3cbc2ea85d7259a218c436879090c7003c43148cb96ae054451b482b90562e621c6c59f0073070401c838d19ad22ee2618c4c9157130c5cc48a3863a46da449c00f0bc22682442c321190d19be1b58e650c8a19ba441d2cd1cca1d02248c321092121ce19084e518ed21be68684e51af521b627688ba90c70c745cc882d89da232a415c4df176520365e085b28f271c1c1b5463b8b7a18ec1e293008baf003c2f085d513420c744c54569a60a4c4229bc3af0bad0136145882a80930124026816088ef151c757839124e910862f0923a83f311d42b440cd8c3e2032064c5db105902162778cd4801f176c06481f9019a003c3c9800f08ee03340fc80c90b7a1ae40f992851d5e0d3437180850bb62c4a042c0cd01924a1414482950bb607e406680c9250a16f435c81f31d5e151c23b90530722175c234800d003e02141a686e30e0a003c580853709861324210400f8bb607e400788630b9207e426f8d6490c7172468a400f819a07e40649285052a0a2400785378b7a1ae40f98eaf0a8e1dac11d830d0dae218c08581070722175c2348536801f03340649285051216f423b81f92142003c193837d18a5003e0f9830d0dae042c083813316a6318c63e800f193920b62e48b4e8f2717241c78b4e8c6b18d468184e7195518d62728cc688ef03340648477039207e44308793199e176c31a479383f2032406688610bb61e4a23bc0fb019a032443086bb0d3e16f443686c70c3e216423b84c7079215cc962882d00c2216c9648391054911de436847701911e4e2e4879290db03242de8aac8c6b172431a486383962a72430c1f3250a0a548da483989be13ac65d40cd8bb6178406690f703f2224c27689ea819b17840fc80cd0b2120d64eb84ef110d1ec62758884819b16f406681f925261ec419385db13a120b626380fb1356046c0c4842c819b07e4066859090570a1413d481386522d3a3c9cd1509ca360a31acc8f169d16462f085db0b92285a0eac5910f2503360ea84c92536033406485bd0a8e4bec310856f0d7218d41c88eaf00861b84049463583aa132494d80c90b7a151c06692fb03a2159c35c869f004e4b2440941d581f6033406485bd0a8e4bec0e886b914ea075434a92f483ab16f40648547019a4bec0e886210ade159c34f926b004e0ebc0fc81d4819b032406684778c3e328a0eac5e10bb61e7c4f540cd819216f476785470ade014435c80cd0c6a11dc87b81d5222220b231ac5bd1056444406282951579033606485bd1d9e151c2b780510d721a7c1d792c9019a4a6c93a84c903ee204c01340cd819216f476785470ade01441d792c90d3e03ec31a897908ea43dc06e80cc8c6b03242de85470ade3b3c02883af259203ec35c80270c6a0c4a2ffc4c50bfd20b631a92748ffb172437741f981921ff406b81f908e220b2417c041050e0d6a416c8fd0b9248fa0fcc5bd0a8e07e240dc0db25b107e635c864503f216ca066c0cd2665204e07b831300861b8405f811a8ad31aec2b448118c323aec415857083f71a6434581fa901b16f42bb83af0cbd1ff606487e581ae24423f1c5bd0f7343bc14a8f948793152c1e440cda2a2033223bc0510a8e1ae434f85bd076a132494d83911d5e010c37087b908ee046a3efc2c31db61874361867123e64af23edc6c50d191cbe275890286f70c9c58740c98b921f6c064837b0baa1cba3edc5c9019217544a384ed1a111f562e48c828fa717546bb47d186962a223e3c327163d1f0e67884e312250dee1bd80c9233e0c2a291c5231a9d1efe2758cfc8f6b2cdc1948a048f63063409947af992a04723d5c119023a038403140c981920d9c064837b057e0df23cfc4e509d627623cdc96d130d19a630886410cd11e4e4f084bb13c91e366778ec484ab095413d45578d9219c2064c37b0c8a032435c85bd03f21e520edc27b03b609f222cc5d5136903262ab851308b21e3405781f70b5a2d1423980c88f1b16f406284590f1a07dc064478d815e11623c4c5e10f11123626f84e51825116622c848d06560c9c2ea898a8f13175450a455786f6191426385568f0313bc270890e8b6b186c8e345578b7a155c0fc85b509b23cf2246c5e10919155e2de80fb03f2155a238c5bd0ef511661bd847108b11dee30d896489231754626447183e616f43bd932888b311642488f0908e212dc3c8477f821214ca238c5bd08b212443c68f0903e61e4a22cc37b0efe0c9c759837b0efe0c9c3c4878103e616f423884588eff0d9c3bf47958b6616d42a883c68f2711c42ea8b2a8f231754586478d8baa2d2a3c4c5d518b91e062ea8c8a8eff07cc35c85bd061e))) (q (ReplayFast.packedGroup 6 0x1a54753413b827617942a381c925d23b3c30f922505f239441c881f11d5d04ee0b3813b054628dc15882d916ae05443ce42b18bce19ba151c2a30276179c158878906a90d8615e840c86ab1dec43642b18276179c1b5803905620d842ed80e3235e069c94d84c90d8240ac8358801077e42ac2b28f3509024c7c4b042b18276179c2ed8c17235e0b7499881f106a909b61d583a917f1019603282b08277059c2698ccf0276148c8d781a701c61bac442888d004617fc13644d38276132c26f84d28dd701bc29144d3986e31c209dc13b02cf0b5c35c81f3061e0c4c0b38a99050e0e6e081823882cf0b5c35c81f3061e19d43b580c702ce4cc45e0839b071b0a542dd413b89a604ec66784c91222038c951413b82760a8e16c86cd182e008c09cc1390f3904ee1c6836103fa00e4375813b05460d843a6931f0756474c0d391af0642223a375c4bd09861c421c6c36100721ca41c6871f0d8220048558ccf00721bac48887190df246ba394c03905b21c1c60b81a70e3e1b0440090ab1182391468884ed12990e361b0871f071a231c5d1856117b91c7e25e84c319d91c669868d8a8dd734442728d7e89a707f401c84d30e52333c38c871f0d4a1bac09d82a3919e2e745e491af034e474a09dce8910021f5c3528fdb0c521f641df8a3d26060a8c79a82a1048a04ea375c0391d1220043a686eb263e137c6d4471f999e1ca41c688e7118e238a38ccccf0e52130c47386a50e3222ac5b18a43173a2dcc1a7871e8e334c7c352862911760c845f38a5d21ce1c6245dc3211175239e5d18321199e315a471c4df17791d3601c8e890ffe428c35283210e99231e01c86ab0d822004375832119311bae3b990ab237e238a269c72909a6239c48844d3a306130c26284d302b2104c314835719fa1bac53f422d845a137427189449187230c27684df118d230e5ca84e311851c463888b9291cf305c07191af05ba069c136c039091a48bc212856900da1aac1368d290d81238e190859091930d3c7ed448d8ad223246a98245091923264648245180213746014425884a48e2465d2f919f9232667a8d009183347c276895a917f22fc623488f911e00e474785c10f821e842c884b7117f13b4473488f91e213b462845a38b46311a3a6c3bf0e992236980888c8c5f0c8c447450f8c5e143a3cfc79f13ca139c4eb489396721394587488fa2ea2b4a446d29f00423a2a366c6cd16ad22160e38e1a8b23164462b488389c63282440c8c3096e231241fc83f09ca13b449f483f99fe13a448a472f907e1bbc397483d907a13b48dc45958b2a241448b459589da13bc654449189221652439c4c1096e2c6a291c523123213a4681452389ca13b44a042e58c52366207accc90a4501e603c80f48037008c00d825105c9218e5268a6a8f7f0c847cd8c7688af115c43147478d4e1d1a3b3c7670f7e3302436c63b064211c2431d1bb122520fe3778914906b20d418e9148906b2df41938ace90231f1c62f47fda2260d6a11fc605047d1f9618e8d1a8fc74a445c547d581ce071c0db924e8fa732042728c5681cf335c17c80e726011ec61938b748e831d0448e84eb12151d0627684ef195d18ee8d384ed11c5178645f84ed16e5176e077832109ab13545cb84e91185115e2768900882f105c22b459194ba2f9c00b8c50897f007c040447188e22e1c27788c288e313b427588c0819b20d427687b0819312fc3a08cfc810b18ec41f89e4807311c401c80c9024e164435f85db08e2172401c89510192049c2c8808503921784066447188e2035c3f1803908e217242ea800f06162f1c66684e70fa640a43ea47e3807211c42e485d5001e16f430d80d706162f1c3ea91df052a2ad23a3c6a90d562ea2238c5c9007211c43fe872f122911c623889108bc30b74884435d8c3a0d72210c28f1d0103263a385c90bc2108401c800f0b7a03245878acf06422bbc163840d09d62bfa3a3c747063a1f8a3eac5d500720c843ea47e38b92176c2ea8039001e2f1c06b8bd28e8f00e418e85c9001e2e6c27688cc8bc317242108039001e17843a38acf01920c849668aee8e8f17242ed8039001e0c745e992cd064e2df22f0c5c9007217843a38b0e8bc300e42e4800f063a13545cd44218072108401c800f0bc217244d146bf839246ba220c4ef145900e601c86bf0bc211042ed89eb0fc607248d785db0b7a17844f581c91d9e187c2ca47e38d7e11042ed800f173e0c7458946bf8fc61afc2ed85e1088200e48d781c909be27fa3f1c4410bb61e4627684df126d17f60e485fc8d7f11042ed800f231a137c941449189da13ac483444180724b2c2488441001e46440e485e1265d18ee27684e51119110601c92cb0882072424880d7001e175e276859c8883124401c80d7001e13b4220831d064222ba220c441117d12463f180390c321a7c74c8039248616f400792cb0bc212442eb82c70392035c488840d246a0c7491445d793fa444c4f4896b135e09142868e3889231f8c01c80d70b7a124416386bf081a23f226ac4ed119112462f084d50072490c30c85bd0922175c23b868914e5175e14293388923003c01c80d7259612442a385bd2222175c3bd881089ab1f8c01c863b0c8a135231dc5bd0072151c35b92cb2486014406b869f0d7e1f9431d879110b60ed493c829106a91e4630c83af0f21) (q (ReplayFast.packedGroup 6 0x136614a84d885fb1c5418082fd20611c5661990448dff0acc902805e8df33b4c6a284b51a39181614286048ddf0f343d34067900e1d0c03346cd88d2208a2b5c56b14e5132e26184ca800300ac39680008cbf1b642fd83d10c55143e3148a7a8133143c84a90590ca2423204bc099012d175e8d08aae8b57091454244ff89da137c49c40979a6e363c27f8096813334ac04c80968b5325642768d1c8b2333dc271891889df20e4816406780ce13bc2d485ab0b22478c271890a8b5732c427188fa89df1384277893b123e478c49945a98dde240a2c8ccbf23c632e227ac781110623e2273c91d09c633ea26dca6d113d019e354806709c6138447d44d189a222dc26f88b289a313b42718b088983222c26f8886893723942718c4886df42ac3eb8e8f25ca134216dc7770f85054635386a918bd01ae0a8806b119e00fe0a8806b007e0dbc5bf403f893601ac0a884e717ba06245bf803917920b6c07186e5173a00fc0b0815b149201ec5d5806d09b62dac25b8bd9069e3a24892880117a21d4409d8e7f1349126e0358151205e2e321b7cad106561afc4d242db95a201ae0a8806b118505ee1b7865680d7139c03584c7093606244f880e30d7e4d0a035c151007227c403584f5098205ec27688810b3a1b0409d88070e86197a0bdc9f1098213d424d815100d60b6c5cf8a430b2216a4897813b25da20045cd8b630fae05ea16dc2db08e101ae4f8849b02a201ac06b859d09da16a22c8c4bd172513d64f8849b09ce062407186bf02b605846e484f48937054441584e713e2126c0a888c3007f131c0718591007e01ec38a45918dca148224dc1511186054441589f109ce00e4260849a8a432a5c91a449b8312038c8d7815b034e372424d8f3489cf054421244c18d5216ac09d8746897f0dbc9464151864205421a3c4e709d61394662415182a207265308c5082a30c844f8815103920d1c25f83230b22175c4f8815103920d1c25f83230b2204ec27688f31136235447782450986148225fc1c902a20d1c43989f1097e03ba1a3c6f903930d1c4f881c901c61afc97584c1098e1bfa260c9f1068e1afc545434782a221cc4f886ab068e130439b84bf064616442b0882c8b23270c09d85911c7e1b3225fc6a10c36118c1b586cb0dbe12fc4fd4737868e1be64f882d90b3f2d5c05ec0bd0f391306077834793e207240718347098e4bac38a434793e246bc0d380390d56463c79a87be82a321cc4f882db02a103c60e7862305ee03c434c92c081e3073c17b80f10d323ee20a8c03910e627c426086230df205441a3882d007227c443986230df213040a8859f068d1c8e276888e868f1aac629834718ae206460a83230e46439a0a8c6230d42118c0a88837219e0ae439b86450be11be601c887313e21304077459f8d561582260c4c105b7073c16d44c18dca173c35583230b3e46bc4e489c3034e1302368c3a50df113062608f34868f1b446264117898e0d1a01fc4c70312038c0b0815b007e045c89692a516bd21ce1908c3c8f8b314c26f8c708e4730a44e141c986420722372c1890dc905460a887c485b7187c66b869905ba0b6c2ba83af0762009a32cc8cb25f2398a2bfc4c3097a2c1a285c4bd1219132e25e8ce88977131425e8d328883455446b828085f321cc58384bb16150b2e56c84e515b9072617c83230a161aac17c82cb08821c8c0e487071d6604ec01c86c1100e15fc3a188bf099613b432c488f89be23a22bfc57f1d4e3ac40729301075e18ea32cc8f3059a23ba220c2cb088201ac17c83230a17167427689c288830b2c28582f9063a1964457835d0a0e1102165c2f9059620d647684ed18991f16350861d0afe0704161883701ca42fa165c0390d561c8c2d182cb10023acc36042cb8a7a42ac9078e4505962fa2368cc530da2315a2d1c46f0b451c8e18e82f9115e138c8a1466f8a7a11f2035c06b03921a64705450b85f203ba12ac0250586070c30e825485f31aac01c82f903121f1435080e305ea46bc5ab816102b61a5416587231b92046408a84b122aa142c09d86bf099611bc89b85611002351c64144cb8cde132c2908c4e8f8b0c8c3558835114648543e248358ac246423edc21d215e172226dc6a10fb6186c365836b09b601023dbc61f1d923a5237cc1a7054d0be63558039213a0c8c17c86c1100242ac3db86f909ca1f168c886bf13850be601c8c4b18b604f44e4846d01c60bd417c813b0d7e0b2c0d38c7918ee150c8f046f989ca464462686f905f11ede071831d09ca2b923ccc56d1d811e2676485768ef718fc14186dc8e9b3b0436d80108e53488c3cc81ab14550a9e153863e8a0f18642f48507043a1062388ca4309be2912375c6290fb23f6c94487b70ca9139e65484e71a011b3652e8c53189e05ec5f345d988ba1762337cbe7048a297232fc8d1118a0b3446645cd85b21b321aec5e906b90f262a383c886170c2c2e643738d5e0dca2e4c21d0cbd14de2319326872b0e5486643cf8c420f3a10ec54b0a6d060e029910e82db17240b64181843a060a017c02f030117f605487c48bb70fd48b045cb814a42da269c83517a906662e58198859b1acc166435589ca3142158c5e50bf904ee09d82b11d4e1a5475041f183e20ad411c42b18276173c158871711fd0ac609d8a290b9e21b2151c2b50c7d059e15a823a82a3) (ReplayFast.packedGroup 6 0x14861948d1a8317061c4d5403f807e1f8c28587e5007f162c2aa850b0b9a1afc290831d007e062c5c482970d6e3da458246bf81ae173235bcb311ed22cd234dcf7715891a3625e89e08c5f18bc3464699a17a4acc4c4468d934e0c744c8463da31a2c4a309cb1309ca2cf22ebc4f121e91736285847188e20c7441e459fa4da2d022cecba7063a0be22c5c613152500ae381802a8aff3acc193857e8a1746bc28541a583ee06941468c928a172164178850a8aab16f47ac80388a1700242ce84ed09eb4cbc195832316e506663978741019a12440cc859485370a6c2c5424f8d52093a260c009053f0bdc24d832b0a2906162a7818485370a6c64d829b053d12ce0d58c88877f037407280268737311464b840118e50e3e4f184e513f10a7e14f8a68868b0c8c5d342f78982138c27689e285cb075450589f5096627b2062c8a909d22a92004c0c5001213fa0e3c61f0d324c041d88574818b43dc06241b78782149209dd2191a1d00260048a2901890026004838f0189019e47e84f48013002403385e70276031435c81f310f9031e36088012156159479a8c2f19a5019e00480670c36031487b80c7036e02041df41b7818a02f687b891080cf031403381ef015d019e06290f7018a003c05e88ff00ce337c26184e30a15019e18a80670b2902f637d8009818a002409d86c303e61ae4350854f06920b5c05e933110f2191c2dd40bd85ae0c3c54c82870735002606282d721ee167c06280c7036e192405e84b105ae1a8417286bb157a02bc07d81c7050e07b41528027001221e2172c2f1018a003c05e81b721ee0b6c18a85d7034e3acc769871f09964c2c1a78344838f0b5c06e863d05ed06de35080c505ae02f436182e50e0e06dc0e381a705e243dc2e68555074220e4346849b05b616ac2c888570e5d1a3691e84b7196a138469742e58bae031487b82f10e46069c1a2849b09ce0d3c172463d81ee1dac021811a87370e6c18945d790b2031205ec0c521ee02f2050d23f09be028205ec0c50bae2d5c16b80bc8baf031416b85d70d7207cc09d93290d86153c32386e30b75175e17880c5001e0d1424d859109ce23241a791250e5e1c8c6b184e3129d144631692dc89cf139c27685108b9f114c1b745918f2216422d5c5ab09da138c53e45ab913e137c450456397d613945f3451189be24ea219ccb309d633aa217c2871b7d0efe231843d1112135a1ccc873093503163c092eb0f02305c06285630f01070669084df1ae103163c092eb0f021f54062878105e210cc0e088828563347468b86311a49070600f8023112e18443a382832335031621982f10f02328c44b80c50382048c217821d0a220e94158848d06d641bc82685cf07310ac643183bf0b860ac2288c43319461e0421780c50a2216aa2e7c5c30ba2175c6d245ab85e20dac10e8897007e18f2288c4331946225c217821d018a0bc428845258a761624613855e8a230efc3d483ab0a4a4204246c2a309ca15f46c2848d0e31128668e85ab180d10be3c080c509410e66437882b09ca30146888d0b1b5a2a02151c881218e344a0e0c1c105450ac63d487f509ca1f0a062c4330732031465182b10f020bc444b803f06d6291c94d84c9032649742e8906a8733328c158878105e210cc44b803f06d6291c217839907220f14497929b0992048c92e882d20c20eac68e442f85e21e042198ca3112e00fc523836b0d4214441c9804114e642a421781230326173c94d84c9105a419c22e8d888b9f007c01186b7045246ba288c01f004611ac28887a7045e1ada250c6bf0bd510ce178836b0f0210cc1cc804109421f541c8869b0d1a0bc401f836b0c920f14523851089431e043ea878101c6007c2e7802309410e661cc87d48d3724bc3ea81cd8aaa048c0e6443385e20dac44280410f02328c539869b0866305c07182dd245d1a6e3c0869b182d22163c087d519460bc42078883807e48b234dc6990d360e8c3ea48819a4640ec68f48738642230a436c4b51a1d215e15091c08c7b17ac093863c8a23132494d8511026e41a21d3c857074e343a3c0c86d0e460bc403584fe8e4722143c0888d0aaa081227fc4ff19f2138c48d449b8e46126a3d4c7a921ce0d3c1a88b6290db0bc44368514874f0e9c1d58cd090af0ea41d58cac90731e04102482da0ca412c2fc906c84931b0c12442fd96a60bf45c1452590c6170c1df44f38bce424c2a783530c82410a246c62d1b010d7e50f8d6085cb115c248872f05aa1d020e6c40f10ad06ee31382e4826f355c09b835f09e63532073c0e703760734927437988ba1492178c379182e0bc4246482b977e307c6bc8a9f1cc235fa178c2f105b20b741bc818725c112368d7837884d7123413585688feb196424691f924d218a48b747c39af615f46108aa30cf6361a3c7c3671f290de648890ff0f1e0de45fd478f9cda244239bc2410b4208e2254c4af020a12a235bc6b7178216ea1f5c78f0fea1f0c39b83f707d60fc47f9480f9296138c6af47a7901e1e9c1eb83e920c5203e82f8feb07ba41723e1c7370f860fb41f290008f873fdc1f9907a8f7f282c26e8a008e6f1cdc3df83e707d2400a3dfcfff07de42323d3cfed07a23fba033c0670d811e768e88abe8f03103c44642058c2a08123bbc80f051e295a3a3c2a90c151cde83f907907ea3fd238ac04f076d))))) (q (q (q (ReplayFast.packedGroup 6 0x265435280fc81730e3417881f1040209441c6861d10b2069c87980dd01ca43dc16b8079001e1cf45e0854f019a118c05c866d04ee1b7a066c0cd0e821a9479a8594819b0334759454f8d86165c1a9441598a20cac4f4438d84a201e42ac838d21fe0b142fa438d84a201e498e86a922d208040f880fd8ac2084c07e84eb0829037e06f874c84a302f4128411f8d4a1aa4633832b13ed02e62cc859b023d026e07d84d50172026a128c07903e21e3c95542018ab201e42f841f180f215642fa4085810a0ca445c411f8d720e3418740798ab201e408f81f10586179c30e82510402036413d828f0a9d09462638189083e26ac117932884031874114841f265107c62ac85eb023e02ac03c411f823e05bc03c418f92ea09ea08fc0790c8e07c4161818f0452047c4ba8e80831f188c13d81ef12e9047e35d8009045208d43b58f45031e047a0f8c07901f6191c31185590bd607cc20f91d680f3173c03c807f0af607c416087e10702061c264836302ba206c09f41f180f2173c00485590afe18440f882c30e5507c62ac80790b9e00242bf8611031235ac067857b001e17ac35c81f30c26200432090ab0eca07c400481a7046639147408297064e08041288bf08c2315ec03f841b03fa097c26486e1215238ac0158dee8af708dc11a863e80f3173c3088009001e01e42bf83a98c26200400781f30d720cb485580090afe0ea431d82a90aba3a3c33c8297064e0bb42418c5087531594154c3ab07524694063c3ab075230ea03cc5cf0ab217ac30e82c300f208a4145827a80f3187420f859300f20024161800f0552031c0d3857b04f5107e34a8a52818f15fc0a880c6855318742c9876b01e60aa4343841f061d191e00486348c77185c31d45cf8b9e1c5c48846418c4618ee32381848c2731bc7fe45cf8012096a2e6c5cd064e184a2e6cc7d09ca314a2cfc1510a2e1b04400880721561bc42cf88930b9a30bc2dc84e5034e0e941538b3c8b3f200485587ff064e167c2728c7918b614ec617846d05d619f22cfc8070de220048558c4f0b3e314a2e6cb13161e167e61786d10b7115566278731188d096e2688327093503be0778327117101b60c486151d3201b417c86830c86096a287c2530db90dfe08881131ad509ae17880218baa333c0108d1b04d600860108399030e155416085cd1ee500861cc82790042346c135c31d0fc502863148c150a1e173c40a4021804209e41cc40218732061c0104077a5e64b8a036c13501b6056a010c0a107320be4036855906fe1854146828705220a543a38de90042077403b855480db01b4050ca370aa901b61cc859f02c201b439380a107063a24400875100de0a64135459f819e18ec1c140a18b3e190440086c109ca0282320d0ab0e3213947228a87035e2c5a31dc2990e4e18ec4008e8923f118ee31d926923f21f6430945558d3213942aa463b863a06cc3884611858243aa2e6c28d1d01164e344889884b7225c6f4825b004d0be607090d283ab075419482f880ef01dc11d419983323e92050c6a5014113560129162882f105c004913487330e6417884d5063a333c45c44d5999e13522b8c4d106520bda2aac69b063a260a125c74b0495153e23191770b6903f623186150c8203f2248ca2f09be28ca1b7c62506dd07b60f6932881b3124406c842c89d318ec066c32b0199124642c85cc88e3153c999445788ae0c743d8445795ce0c84563441f8c220a3494c426d998613a448140d991fe03642aa83290199036601f8457083e39942aa8717031a499c0078e6d0696036425886cc81b311c43a08491035e1a9474491d3024a20041d4826d0ee606cc06c88f88aab107c42c883c8a6b14ec70e450b8c5a05b226dd251242511c626d84eb1139107e178847083f3008c0fc43cf879e107a265c5351a8511a636186ce848f06bc1234415882a164a0b6c6a902d906661eb8f8e81431aac5d1403f807e0664050822b0a161ada115c22b05124a12050c6e30142132c0cc850b0afe11a492f40a18332142c31a86e3099611a405044efa4220c9c61e40a18a1606640a8855503321b0440386f10a160282234c4c708d21f72050c57109de1ad431680a08df7448458746e381ae132a35bd16909d6105231acc3f064e346a2b9c0eb049d13be37184ef02f630f22b8c7c5064e2e222a9c9cd06522bba28bd09d064e0be2265c1990a1610b225bcc61052d054635486a70f8e0542151c4c3054510b631d83271079104e07d84c702350d1e8b484b726390afe14291b483330d1c258819901ae0afc2c585550bfe104c8c181871ed10afe23490f0833323fc2c583470a2e12c401f850b0aaa06342168ed30e3e066416382be83330d1c285803f0962145c216871f0b163b4c0c6855503324b2c15fcf69099506662c58199057e145a216c18d062e1afc35b89ab085a08dc2b94521898a341a28bd0eb0df5128e2f985708847061c08f43478e060aec03380d70b161c0c14c8555068e00fc03380d708d244ec18b8516868f18d41a387d919950c5e0c680fb0d6e131c3d7411f823e25ec08a425d8a421e7a115c5e51c09068635c828d0516097414784230342154c18b84a304551c0e2c586fb01ae43fc2aa837d069618d41a38fdb19951bee87f88fe8ae307ec2b846e389de1ad489280a08d7f03ec26383c88d6f063426380fb0231) (q (ReplayFast.packedGroup 6 0x2792057c01304f202ba060c1af018103e68fa8b16818309bc07c87530ce63de2057c013030e02bc258929b0d7603ec01e818b023201840609026815f004c0b791f9001e004c0c38a37028201342b484c9015e4b8c7448801215606bc0d98ebf0abe033c2408679023233bc2b98ce0815f3a24404876d0ffe428c40386f10d4a139495084dd218a13e4434886b08ba054c1bc865b01523aaa009c013009a156409980af00120762099c13322d2055426f916682ab04cc8b483270656137c4c3413384b6004c04c8559009a04b408bc03d098e02ac0c48117135617ac03081dd03de46d4143823a825b059c092d2a9246500f617081ec8027004c87b803d0935039619584c30d1900f600990f7001204ca009c03d263a0d1c007804d22d21aa436088012156004c09283ab0ac9004e026800f0d520cac3608801215645a41d584df0f36004a03cc3270df628c451785110c0100f6026800f0afe00f40a886c1100242ac19680e500f20654577407982aa0eac03c40e58afe0c9c0a886c10ffe1eb440090ab01ca0eac26f85b91659039637d8b0714624984584403d807a03940f981a3124a0134007857f0c26200419690ab00f20eac096800f0afe184c3ff90a30d7201345188a5d188e06bc79a8c510c2a0614312927b189101e603c85648347003c2bf8613100207cc19381b1001e15fc30988070de2200485581a28363186c23185e70cd216d41b7829683470c9c02686b9001e068c74982970c2a0614312849125ba18f20d1c3270c0228c451792dd0c4a18a40d0c29702ff18540c2403d81ca0134007803d02fd06561138ae482ff15fc0a886c11002059c49090ab02aa0eac75f91d882cf0c9c03b41558df64bc452e403d899215fc0fe800f0d7207cc0b385e7209221f4007857f0c26200485584c91faa183402682fb01de01ec0d09051032e1c3c39c86e7007a0c9c09691d90ac605540d982450902314201ec297059609147228e8f007a06c20b3c1f3001e15fc30987ff2146013403b83270b4604b48fc817f02ce0894623417f989631f453181af23a5059e00782d309ee0d2c679824e82ab1b0440090ab0b823afc14b412d8d4a466203cc0790ab904962ac8728823f0c9c59c8a35213e2d3a072c0e5013101e633c8078813330f42778327245101e619381af05da120c52e404d8132013442c86a100f2003c092812d05e2047a096c837081a05e419e411f809a003c42c9231023e1a84004815521ee069c0b3812c823f002408f412d9e6a04b420a416780123acc099c32b05ed04b68e984ed12ad049602682f1009a039687b84c0817b1b0c2384099817a01360268099056e43fa04cc04d0132065403c81870265026604c804d01ca06540c390eb057e0d8c12e807f12c5039604c8079009a1ee4007929b0992059c0ca818702fe0c5436080e504ba201c3ff87ab0a761b746b5874321461eb40818125051604b20cac0990109059e264929b013201e42ac84d5217202140b381790ddd05fe0bf82990132003c026831503aa1b0440386f1030e196c229825d0dba01fc6b582f9054e00440ae80db0d7a1b6a0bfc0990c7e09720b3d0eb0099049651189f314120f0416984f70b1a0d2c24b811b83c233ca072c813142d026603c804d058202640f987cf0dad031e69d84e519d902e607d86bb03f2455c813409b86c6258a04cc04d02de01e402680990c46003c94d84c91faa3f4c365409985824a6c00784c90f72156423283b320fe065404d8099052a0e0204dc0d9034e0c54160800f01361b0440090ab1d3a18e4136409b8a4212ec0bf82d503c20d2c199404d80f2003c2ac804d0136031c07d80b9098e45a426183ab1fa641fc0668715009e00941e282a4819b444c08d40c781364c74354800f097a1b04400832d0d6e45a42b083ab08da084c24184ed024a069c176850f10fe22ba05cd2ab013701340f98079013646d426c93288137013435c81f30ed601e42ac809b04b6062405c82f91782068c3828581125d02e6026857f001e0ea204dc079001e145c0f884c90c1a3f54854404d8ab2039406384c70172026c12d804d0d6d02e607280c7098e03ec35d807901721874161866b081a104495c82950d961a1c53c40b981ca031c07d84c700f2003c2ac825b031226ac03081ef02ce0abc8da9165034e0ef45fe8581052a0a34307892f01721a9c29282a30199031e03c800f02a20944063931d04ee45a41e685610782084c7d680f2818f03941288079001e1564161840d062206243ef83b31dae3e5c7af8375018d0c46072807904a20b0c206842c84a305440078251263a09dc25e91690d820eac332425180f2003c2bf8613100242ac12882a9834e059a05cc0b909d61bea13bc553064e0cac4c6425184a20eac00942519462180474e837b0aa9039607292aa809b188c36e828d009903960fe80e501de03ec35d807904be003c651841b00fe497c10083110cea42a47e98e3306fe00ac6fb42018d2a1a1c854404d809a46d20b3c1ef02cd039607292aa81fb1dac01340e582a2003c28b80ef01fa0b0c0f8863f034e039479a8297064e0d5463d40e5858603920f8c51700f2003c2ac84c907660aa483f40fd81de003c2cf863481cb094c74040cd8d8220048558c2f0c7202e66218afe80f302e49188251017201e418b825100f215648b485f10bea) (ReplayFast.packedGroup 6 0x68c272922d098a08640078a311d124b5c40386fb0de23a949424219802607b2103c5e50a8e080610e905283db4bfc62641e1a2b2494a0ecc01324b906de0f080908347068c27281b3245a06dc68c84c5001e43ec40381d90de217620ecc00f08ba201c378865b0532195431281b709ba08b46b78381051a29020dbc4c508ba4b5c2fb41b385762dbc94241a380264be20d0c0130cb1062e30f8784830b004c064417f875e0ec496440198c5a3672009c01321ee05fa009c0130032174a0b7c61d031201fc23182f90e7614da00cc013003205bc91084df2415046e2ef811a82df05bc13c817f802613fa0a7c0d313d9046e2fa903e803b081c00e90f881a30d2c08d40af85c60f2a050c2e1029d01b63f6881502cd0066009816f003209e427f4019802605bc03680a100320b7c0bf80af01a105ee16f836904b101b6057801905be05bc004801302f601b40bfc36914f101b60c284ed242e01b445e89530b8605fa036c06d00f505fe0bf807b0b5222a44af892b12a618c40d78af9036d06166928d17162a2a146758af90b8606bc1e085250562485c0bfc06d09fd05ee057816f002615640bf80d18026034426f8559024e47dc6b381c11a5a080463940d18ab2049c62a8d251a2e34841008cea815f00641b491ac813b062417c874c8033006404e816f002602861618559242e1cac27f409d8032027405080130756137c0e091f71ace31cc60d818b163102862ac85eb002631546928d171a42301c1a782a905a9027600c809d0c3a0b0c2f39338813b1ae40f9876b02de02ac00c8013013a02842de85d109d613b466d895d0c46062403f82f903621d12050c01302de006404e81f301561ae400480af15ea2d645ae8ae1164a0d3c35784eb1606188c0508641052d02be009816f003202741d581f301561ae406884ed015e35246a684331a8a24ac31181d8815f13ac27683ab08da12d405787ed102a061435781a1034630d45fa8c310c5205ec60a41a38c460b3c337847d192e16a429c834f00fe1b4c0d88890834333645ff82cf0cdd061625a846d075636dc4af8cdd1b6a06246b58f9f019e06cc3e440d1802605bc00c809d03e605bc05586b900260344320843281a313ac26f816f01561ae430b81f3030a18941d5801308da12d4057881523ee1abc3698c73069e19045ff40afa1560cb42b282ed090502760f980ab0d7215646928d2125be02741d386231a4a02ac67586af0ba24b7c0f986b90142190468e409d99d61abc2e8809d1a3a3cdc60a409d99d61abc2e88617030a189453d845b0c8232b200cc0090026174c009816f003202bc068855902fe02742e1819589be359a04ec009013a30446a68a8f1a820b3c57c81af0a761bcc23d8218813b0eac2368f41013a2ac452c853b059e11f2068c5591a4a345c5428c070b861ab40d782cf0de605fc7dd40af801202ac06a92db0bce13cc05780d1086613ac66e896919b2068c5ff40d58bce0d82068c4f30bce02bc1d584f30bce02bc26f8c1b015e0b3c0688c651a9a2a3c2198d45069e16d429e82450c4a05aa068c2cf08da034455f8ab70d5e19ba068c2cf035e3afc3e087cb21461d5c06885b5081a189414c8269251a30e4357930f0da503462758cdd032a3362057cc551a4a2a1460384a11a3a0d3c167853d02d6200c31282470b6a32b204ec4df015d00660b780090026006457a8b59162a28e45ae8ae1069e174404e8b510c5a1ab4113409d8012174457a86b9015607cc59286af044e13ac312862903422c0a00cc01302de156400481fd05f6027409380d101aa00640bfc009242e045c27f40198a3247dc00c8c2b17ea0804608401995f200646328a8f1a820d3c3168226803311b416783ab096a11f4275853f0a8214ec00c8ab081ab156409381ed1b6e36ac39a8c350a761ab4167821908f611f2068cc551a4a345c6908a85180e0d3c28f409d802605bc35c80ab03e608ec0e0809d18ca304454785d1054206bc84b82e708663514312817e813b004c0b780ab03821ae40f9823b1f1a0b3c009816f08da47dc3578519001207f417d83ab0ba212d423e84eb09be14fc2a0813100331abc23681af1d7e1f043e487cb21461e843aa87710eae0cfc24180d501a200641a782a10daa0ddc1378505013900661978865003108ee2ac8c551a4a34846758a85180e4b7c35785d1035e0a8484b8d1d044e18940c28615074e32b422d92ee844f1fac96e4225830e0be2109c07f0c2206c484441a3835e068a100c53503e31d0c3c581c390321fbc0b3412b838604aa0f6c3ab1a41076603f820708a605220eac2ed0c9906d623685d683671d5424141b18e0a47fc21d412b847608f40308bc1101a49d42db8661072204aa0d1c2cf032b1abc3b141678c5a059a0c5cf890b7d05be009922c82cf05ec7d5415584aa009a0a7c1b5094d030603f815f0c461b2c2c982010cea1eca057cc1b166634b46b382cf035e1acc379404d83e6475a009c01305e202bc2b8801302aa0134258816f02cd01360098155009a02bc00781951d12200440385ab09a242ac0d986f1035e3afc72283a50902019c0c5859103620a6406081a3029e185448b41b186ce4ab20d1c65b1fba03020cac0af09cd062e16384630c364ab414a91ce82cf06345974155922202be0098279015e04cc0a9c32900ed04ce1c784dd09be))) (q (ReplayFast.packedGroup 6 0x12f430e82c31d121ffc85187ad029649ec9308625099a033204ec06d0f1e01e2048c06d00f2024404e806d00f2004c0508cd109d6343a050c01302de203a04ec1d900da01e4048c0d706b901b60fe807904be0244006809d0e2e01b400781510afe02e43608801100e1ffc3eb87430de2428c06380d1014212dc4088627041621c40b380570dd5034603c8091001a0274036871701f21802063c09d00f202440368717001a03e451840a180f2027438b8091001a01b40a8800f0afe1b0440387430172028407c86fa81430344050406d838201e404e8717012200340e280b9018e10cc6a28ceb1a8231946a685c709da01b449587d70dba090c94b40c7a3ee083c324862102ea2be42e383c1018e15d43f3811720821be425a8543025a2c5424382eb250d031e57c85390556162482087430f16070c063411795f20e943f385c707824104063806d065a045c0f891e2822f0a5c0ea8d1c818f2bd464b8c5505d6150c2369286817301e421b8090813b01e404881c5013a031c6a48ce9007e1df405c84ed1251031e04e80c7245a003c04e929b00f2024474487ff2146045c2728d26822f0034672862d0f19027603c8091013a0714060c03f1979027604e91f881430b3484c409d80f202740c985230172173204ec4c9253601e4048800d013a19242468fd9144d027603c8091001a2be494d81c50d3e02842a483cf1eb23ee41d785bd004e03dc06086c1100e1d0c08b809d107d045e3169125069606dc18640c1a4b2027606d80c0812301e404e87170122004c04a811f09d610a204ec09100261d9a04ac1ed1a1d02460958079012a06246b580db0c4601fc0d882f900261c5c04c8117078607f454680910d5e1ae40f98bc10b7616dc31285bd01921b0488b880706961bc4419865505c2114c04e412b80f2025438b801303c206ca08bc45910d902460098a8d078603343168099024e17ac03c862301221b140bd86491fbe1b2a048c01305f602440f680d188da0342048cb491912343c611846d012102560098079030a02e4311807f0362025404c84b90c22132408b86b903e616dc3b585510255045e0098099012a12e4311812704260f04066c7331b2d02e603f82c1030e0e046b5815d06c6036c09f4091878218b42e386af16320d3c40a88170ee61e1c3c5839710061254386809081331d7c69e40959f4e35f203cc013012a04c405c8079098e03ec04c815303be1afc01f81cb03f2187c0dc857501ae033204cc117013204c208bc09500f202ac263801303f2068408b82da83431afc0d04079817204c403c8195a2d2137c06ad167064e47ea03cc09500f202e409880d501ae065421640d5817204c400980d5043210a206ac1310172004c03c809501aa1ccc231875f097a003c30987ff0f5a079411881b503d901e60988079013302e404c4079817204c4100820700f203e626f857f001e184c3ff90a3100e1bc4112832701f22cc40b38b2c844b31d4638846f18da034462c40798afe003c30988070de2180403c8a31189e311c285867901a1086627581ec840304c405c801303ef07b426f814a81a31aa425e912f0ffe1eb44038743001e0f04892862d092a03442c741e5802604c405c81e18eb613b40f64131826202e491084df2641072e96580fb0d3e187c3db8ecf076205fc99481f70b420a92066c8dd019906e607d861f094506ce009880e8263032409888610365068e35f81f9034506ce04a80c90262131c35f81f90342485a0d1c0fb098e1a7c2c1841300c2009c15283910aea08d42b741a1807a131c30f819d234626ac0c48582833b187c0308027043a0ebc11a857482630324098809501ae14540cac5e90a0e190c2da413181921a7c09886b903e61794942822b0a8e0d340e581b90692009c10e92168263025405c81c1026205d60ca8d16826304c40ce8cea826304c427f8189079a05d47a083c10b8e47dc150862d044e0dc481c8289206505d65488c5482db13b447a4131950a12d41e08abf02621e741b9850321b5032600980c91a1d047e2758cd08193004c90c40b9999e025600980b9023e032404a816d0f6a035c042416d94120ca459e4095812a02e408f80c90806004c7d380d701dd025604a900503410256064811f0172004c6bd81b31b062a8c0078d8f02da471461085ff1d2e20043ff87d7214602546c3857d1c8505b66c781b31b06003c69b84bd1d2e1ffc3d692611aa9025607d81ef0eee02548da8bfd0fa22d120a5cc6b064e2caa064c11f0296068406b80c90109054e4a1832b06522bb2064c14b023e032406b900501dd032608f8013019213740f040c98296004c96680c8829702e4950411f823e02e46c680131afa035c92c412d8d5e48743a491e2823f004c05c819324ae035c92e40b98172054c91640b9826648b409681a3245a047c0d081b3007a47e44888ca3044a16bc0a584b10171052e0078e891bfa08b208fc013034648b40f28fa70a2e003c17d86130296047c2f28547040218d208fc8070de2145c325815102da047c63c414b82961f4a0b6c7ff2146201c378874302ce18b496b912521b6217442f8c5b08be11540ba816c83cb068c91681a103664a6c10c416da36205b4048916b0a8a079210cc219225e201c37891f9122216bc116c00f0c5a449432b834b05320e0210cc6a90d4e34ca0d1c13308ba) (q (ReplayFast.packedGroup 6 0xdc043c00d042101de012801f03b901d6144932c80c714ac233405d80ea17f43ac405784ce00aa014ce5d1cb61b2a00ec53d00fe0524229801c801f00a40074041848a0102010c00d0042136a020c629067205ac3b78673103a3052014c2f100ee00a49164037801a0082014c31d001a1092013c00d2322002427a400f824a003c00683190849003e03b80090266003418f842480173ebc5ac40078d261a243488695000e0714066867524f1001e3488fb90026454436186210016087497d856f001e2b7c003843122aa0eec2f786d9067a194c1ed83f10c561b843fb805d19ee13b449b400f80c61b0c20c882e80171b0c009841b0c42097c005828b001e09c42b68275051a0a3c46f843d07fa438c22991870e1244042fd84050bde11e4380844f006e1fe405b400f8016004c8a88e9b0d2a1a4434486930c4203341d78441080a13f4007828121a2021a007c6c50d860a2c280805704be001c218827300821b642f781ff001e0a54380400f8c4a194419d866d13fe04a44dd400b8d223ee436180130c42002c13f8089033e001c46b808680171a4434486c3002618842b6800b04fa237c21e86670512438c8c387010c560a14202850d050e14042dd83590b0e0cd4126400b8ada004c20d825f001e009c54a9187216601042fd84050a1a19dc374829505220e240be800b0a021e8c2fc824a804f1b0c2b68621004d003e009862104be003c361856d004f10d487191550cbd003e56f8a95230e0104202850d0bde13ec33b829502c602a438082910bf2112c007850080271a7c03f818b0d3e092403f86210052004c7608439075e022c0af877b004e04d489e408b8052004c76083af01b60342014c0e301e1004e014807f0c421a7c00984cf2162010419b40298312022c03f869f004608741d7854b125e00a4871839f038a461c06a866301a503560c486c50d1248bc85984a909961ba2069c46b0f321dea068c0270ef5028635880a080db003403640cd8d3e15d4363869c819300348c840c791a6034c5d040c1801a115c59292d1175902e6006839c815f2f7c0108bca8157283405581a9035a28e2055ca1303522aaa04ec2c1038a0272050c01706ae3bca013c1d1037a009a04dc00d01fd02660ff8f06812b0034049c26b00d502460068398807b04dc135803d01ea34fa042c00d00d501f600684d280db01b45dd4079835e06ac56a8009135101b626f8ba080d306bc16782451c0e1f043e587a10eae12fc19c403f8b320f3201ec0f506bd003e02b8068801b0034918800e80270a34143827c801f0034004803d001e004c03c92430bc600fc93c82870776470c3fe403f807a004c00682d7001e490c6ea839505e9003e01f800f001a00240098079059200f487b806d00fa1ae416b91d7061e040c88a835a80fb216400482c900860a442f785a70536041403e86e080db00f400682d7007e003c0098dd5010a0efc87b800900da087414f40858a8e0b5c0df81a480db0034009856b10b1004e006801321ee0b6a01ec00d21ee003401e800905e213a428a803d807a00fc006806d03a606fc03c800901ba0efc3ed83af0be62444040853680fb03947594079839e2162036c859001900fe879800c807b0034007800900261c940d9832b1069003e178800d801a003c00ac09309be0242007cccf002a01e404c800f0ace188407d81fb0ade1aec01f8ca2801f01e404c8621001a01b42f180951d92003403c800f01321a7c00a8547007a074403e80fb0d76061c04d83c50109026e964802726520e8423a85850086430204ac099001e01e4006807d0ada0304045c1870c421a7c050406d801e0264006806c810b11cc28984ae802b003400a807d812a350a034c19700d101b606b85f2802b01e404c86210d3e003c00a86b90a8e132494d818700da01f4767856f154e07441da84770722010c76a86e1023a0c1c2d2407d8132003c03c80d70c42003403e90eb222605e4764407d8132003c03c80d7002a132494d806d08ca061c35c869f08461b8408e80e11c760c1442d8bb5011501b603f8187056e026c1c040158132003c03c80d7001a17cc2b384c9030e00542328605010a444c06b85f3030e005403e83ea802b087400a806c814301fc3c24099801a004c04c8153064902660078079056e43aa04ac4dd0121024e8b492208123035499040858c4215bc2a58084807f0ebc0bf83b1007d0216310856f0aee1a2c0e880fc80fb18840e8878900964412036c567004e07442e4403f804e03dc6d9876a807b18842a681bd0ae9003e006808524b1003603c806d001a187420f81ef265100360368079007e003401e800f00f200fc006806d019200f631084c701f606241e480a1262d003601f807900da003401e800f801e01f4036803f00261da426380ab0e6602543a7862d098644940f58f2a807b01b401f8079036600360068621098e00f40d1407d807e1c5c03c403f80f202bc04c81c5007e024c057807900da02640e2803f01de071416086ed00fa07bc0488239007a286c0ce409980261d9c03680af00f2004c0c280b901323e9a05cc07f238a061c4b140af80f2076465e81c524b2024e03f915d012502864d58237046a08bc0c7409989ca0252048c6bb015d01b603c806d0586024404c81c506ba027631f803e813301e40368091001e004c04e8099151a) (ReplayFast.packedGroup 6 0x1eec1b683b3014e248c37a80c908360e147da877909be101a0ecc6a107ba3ec432885cb06da021a0ebc1b703a607440e58fc703ae3f7c2d6890883af07f4341867f0c4a07642d8403783a607f40e881cb036e075c01b85a10b5a3f1c7ef81d983b2176c77e41d98ca21a7c1f48f97076622c420d84931c6500de0db81d703a607440e589090b3608a48a280371f620f747e540378d3e00dc7d0844f07ae3e2c3dd83b30dea1bdc20d87791fa200d471389231f6a0a2c1c584090bf23ce201bc69f0d4200da0ebc1d303a2072c0db869f0d4237dc6f5859b045237ec6e580378ca202e401b873483ab06dc34f85f51211074e0ea81d1039606dc2d085ad1f8e074c7ef41d5839606dc0ea859b1211075634f86830cfe2a0a0e9c65100da02220e8c1cb036e00647af8f531bae16841ee8f4c839706dc00c81cb1bae0fd47a941cb836e072c0e8864f0ca63f2c2d683e31f4107460e581b704421a7c0ce83e307ea3e847c58581076622c4028841b1c4e124c77a41cb836e1a7c6f58653039607f40ce83db1bbe378c1d988b10b02106c6dc8051039f124c6e541cb836e37ac32980190d3e1b243508089042e372c0cd81d70516076a0a8c01902a2386470682611c29071e77e80190d3e1b243508281032d07161488dce8387006411c41c180323d347b58ec70f7a38820d2c0191bae0fb47a4404f8d9206948ff934d090a013c0a18028837f1a7c2f541bd835e2bd20ddc8d9125906e60ed81d6836f06cc350818e8263014400c869f0d921a840eb84d5126a0ee42188130836b1a0c364828b0c1608320d9c01921fe11aa0d8c69f0d4204f20d6c01916dd06a634f86a101fa03241d680dc834b0fdc1f68f968347068c7858de283470f541f18dde834314a4453419d87de0f9c6f5418f8192137c07a40db948e3dfa03cc6a100f102de17f8b82812b1a84077407981de1a8406084f7022d00f634f803c8033067c05b82bd003101d63509240803302dc006869f0d061a1c36486a1012a00641198289085e36ec143828300d6291c06d8ee91e5a01e418c8b9080330064341867f00e9025615a80b680331a7c0c785eb033a1a8400c8175031e067c08b8095010d067e667800e833b063c34f8126812b18b41448fde80331a0c00c86c91b7500660c780390c923f7c34f86a1003202540928d92812b1a7c04a81bb1b290256350812480331a7c35080190c62189c01b8da080331a7c04a80191b35063e15c869f0d42063c16381d70be20c2c77e8197804202aa0cac04f0b01064e6e78de30b0e37ea0c7c2bd016d062e1298dbb0f99029e85c80a682370bc400680090c96097c164829b023601e40c7818b0966274a0c7c009144a06ac6d1418b8012192c178825f059217d42ef800d06a21e4c82a40f982e603e20c2c06d1386002406441378d061a7c2e2405d826e01720c1c13712fd05fe09b82ee82fb04dc2fe417b826e060a0bcc137211505ae09b8f1282cf04dc7804163826e118207cc1371bc1038e03687be81b7326c64f8a4717ea29a46d68c9681a34cdc0ba406d81a20bc40368323063e038c62a40d180da03e4191831f01a22bd2036c06d03fa036c00a40918b160a5a036c00f00da0cac0b186030121058e178800d25d6178207cc1fd01f20ba4068c0d101b60c6c191816309c622f20b1c279001d036e06d800d04f203440b184e311a5058e13c800d0652138c45640e389be034206dc0d103fa137400680e3178503460b1832301b60bc40684163801a036c5dd832905e22b2206dc00d02c62ddc19580da82c70c8c18f8c7282bb0034194831d1339054e0ae8a03001a2ef40a9831b1669054e0ae8a0305e2054a0aecd7500122cd4006927082a70c7c63a415182a209941338f2882a33b841318ee4829f127c382414b829e264a0a4ca0101a300340688bba827b03f41d580c8826f00340a88137064204f4006814b026e00240068151063a05220a8c85109be213a0a5c2f1026e052c191831d1049052e4138137001a0ca44204149908a137c423413d826e003409e884d10860c8c0048828827b04dc006831d109904de09b813d10ce0524424800901b620c20a4c13d0632219a09ec13d103e138c43a413d827a1f841438a51027b21dc26e8874826f003442941359ca6391c3288e5e8267186c38940fd83ee03f45a44131a3ba0a02096cec1109618fa04cc0a521be0262053c3b3076e012c05340838102067c041412b884e1822094c129199e0212094c129001a1672094c00905ca00341a2412582ea0034135807c823f0d5c95f4117801a44d207ec00d22e50086010819481f7003420b40f9801a4a9a07bc00d256903d6006830281e300348ce4089944202244e8800d213502261788089144103be006813c81cb0d5c02040e3801a1a62070cc9b010e002406d8a2081b300345dd407980f2292a06ac41b01b1019e314867a800f035c003806681a30c6c59940cd80d60e6c181840b08023f12051c4e312b1001e06b846324fe186434f80d50d96164c34986910d2a001c06680a301a1031e0638ad481ab118c93f86190d3e1b2c36f800715be035433840dd801a102a06dc31f00d90356231856d1f924c9a069c6cb0d0e0d0a068c61b09ad01e603c8bcc816f1a8400a401d8c52188c00e408b85ba42bc0e3404981c646bc0c4804911490226006862e806f)))) (q (q (ReplayFast.packedGroup 6 0x6c41b6837d07060a340878291016639c47828e471e5205cc1ff90ed0fd102ce05286fe8007000400580350cfe1a1401e84ab1e32017c242801901763d24052806d1cf205cc0598f0d05263e6422880f9000605ea05dc03d0cfe1a142558f19098e006434f86a1216a0e4485c87370042038a02fc0190d3e3d6c03680bb0836017c7c988b1072242e471780571df1017e350806d00323d6c052864b0d3e00c402f86fd0ec20acc1b6813c8177006434f83b30ff6033c7c9403d806a002c000803d01763f3c06e8fa90d3e13241eb846307663e4a06ec00d00321a7c8ff83cd09921c147c9835308c643fc03583a6817700f401a83e11f5247fc1f68f92807b00d401e80bb01ba0f8473e40dda3fe0fb473c40bb807a002c00080bb1d0d00f601a800b000200643648173007a122c24780bb1eae3e940598f1b05262a8433540bb89920064350846321fe037427580c8807b02ec350800d007a030205dc01921fe1a8406040358cfe1a843428df30176370401a8def0956122c94d8531031a030201ac00b006a000400c869f0992118c29683b31bbe033e1c181a8806b02ec6f9800b1e32131c2428dc102e61a7c35080cf1b8e043c2338dbd08360ffc38d87211fa2450401a8ddf027a01b400c837d051a374c14888551b9d00d600c8dd70d3e22c41c890b91b7200d46e540cf8032375c34f86a102ee0dd41c18115030a03f41d581951bbd02ee6f986a1028e37bc05d8485028636f401b81011b8e14c428e80ee817700346f980cf017636f2067c1471bde003406781430d2e122401183c71bc5051e00680190d4204140848dbd0706051c0a78dc902b6059e1cc8a06829f131c007400b8016053c0b38485033637046f78033020a36f20cdc0190002155c364866d029e059c0cd8485001606747e081050066394a0cec0190002155c364866d029e059c0cd8485001619fc34283dd07d2067405a84a90066393a0cecf8f093e065a0cdce831e3202d41f48e7882cf053c005800100321b243368557007e059c6e08def0efe13220b3c97d099214cc0848e8307ba39f20a7c0190002053c2ab86c90cda059c01f800b0d42066c6f98def033a378a0cdc0190aae1b24336803f0d42066c1ee8fc11f860676264848f1cca03020cdc0191f523d340b980b305263c420cbcf831f160f746ef4167832e066c0b381731f860fa46f9419b80323d4c1f48dd682cf1b2400c8001029e155c2f380eb1e322ff43368197090a015432581671bd637cc6f38089083a110c0b18519001d059e1f48fc31f6a112414981671e2d065e00c80010d9219b42ab80eb1e3202d42428f8b1bbe3d247c9844302e6059c1498f0c829f000400c85570d3e17c400c86c901d31914336400b8cfe1a14258852f001603ac255929a81130064074400b80160222074d349015a375a044c4b10a5e00046f58089012b011c7294089896214bc00c86c90cda155c33f86852536457c05a84a8801712c429783f31be637040058047006e36f2023c143090a4a6a01bc01902020e0a005c51b012900060448037003208e434f800b0002377c17983b3036e37ac36486a1217201440128391072601dc6f184390e9a0f640238def1b7a00340198485099203fc0d08dc1091e37ca000c1b7001637ac00080190d3e1a841e883e71bc637dc2f585991bf619440068087017243ac1d583991a41002e04481fd006e06dc34f800b1e2e03a47c5915f07ae06747e08fa11f8e17ac2bc85991f1600c400c93490d061b24350800d00be1bd43f881e906023a0c0a781091f6a10d43048383019903a60db803700163c5c00c9349011207f434f86c90d420ecc17980e91f420f8c7e385eb0af2065c85c8051004a0e4c03b84390e9a09d446e8f391ca621ec41d872c81d31a7c01b808900320e4485c82388017000404481fd006e1a7c1f483dd07ea002c7908f0d1e220ecc458844d016a106c7088edd1e4a1944249400b87ba0fcc1f48001011207f40db80190d3e1a840cb85db0bd615e40748ef11f1e00342cc8f990ca2021c87583830732043c0058e4c81d31a7c36486a107660bcc85c8051089a00941c9807708721d3413a80e91e66393c43d883b03c5065e04480370385000604481fd006e06dc00c869f1ea6375c782934900021bd43f883e907ba0fd47a48f4d1ebe11342f58a771dc9000600c83e91e921a7c1ee8f4d072222c438a80008113006434f806d0112065c79f85f51ebd065e0368089036e1a7c0cb819b036a3cfc2fa8fc6836b1a7c2fa85da83371a7c0368089036e066a0cbc037014e02240db869f032e066e6f586530bea37da0cbc037014e02240db869f1e7e07542fa8fc7038e0fa44588f96814f029c0cb8dcb04123b720cbc2150d1d029e00c8dd71dca080c782403780321a7c36486a1006e029c2f685dd0516066c77e827b032d066e00c869f0d921a840cd81b8814f00640538037037e090206dc0db0542021a040c01921d6020206dc69f0d4206f464440a7801a08a401b80190d061a1c364828b05260a44111823f0c1601ac0da80da806f06dc00c869f0d921a840e581d103a600dc0538df71bd616842cd82291bc637ec1408dcb07a219446ef863d010e0bcc02582ed21d622d2053c03704be074c0e881b700321a7c36486a103ae16842cd8229050245140ec8fcb1f42113c1eb85cb1f16) (q (ReplayFast.packedGroup 6 0xc0d9800100b616f4017845307f21cfc40386a10362032408b8f0d1cf2137c7448301177500be015800100321b24350866d006200bc242811302220e0c0198135010d00c601580190d9219b433f86851fae3d5c255852f1f9e3f043288096805f000431984c8805b000434f867f0bea08bc09b402b8c4a000402d80190d3e1a84006800f21fe06c407e80c90056130c07d85d507323a247958189100e13c439f927d0a6500ae00086a10032003c87f801500c203240d8800d0d3e19fc342802b031200b40888103052a002c2c084ad018212d414982fc805b0004016810b001e00ac0c481610d42006487f869f01fa06c400686830d021b2414a800b051e0ecc491829301a60dfc102847f16da01d45ed8ad500d22e0a016c00f005606240ad86810d92046414a80c3051e034c09f402b801e1a8400c90ff0192000400a8061001a1a7c33f868500560bcc2c088dd005a044c08384ad018212d472b8e87018e0bfc14a8f74805b1a8400c800f21fe00340168a07018e0c6445e86a10032003c87f84ed019100b63508019001e43fc34f802b05e623740648e471c7a0dd40b6402b801e1a8400c90ff019200040d88f49004a3b0c1ba8a071c9a040c14a800a804b0094000401f80021a8406481b10d3e0ecc4708e1f003e3b0c012c113021a033a00fc0191e920004350801500c20dd450388f51c9a05147c28ea28017003400c8f491d8639e47b38375016d000e000869f269d000600180010c961a7c350800b00560fb41fb802d005e013c252880510162d9c1e38aa1034a179c1a980250046007c7868935025203fc1048eed1326284c17d81af013100b6007800b00560f841f683f3000200b42318fa0805f003c005802b0962000c000802f0a560472017c0190d92155c33680b522bd00ae00580010d4200bc0158dc10062118c0238dbd006e03c2018c02b1b82002c00180010d3e0ecc6ef83d3074e378c4058b67094a0d4c094402b805600be005800100321b242ab866d1bd60f641f28de3016a377a015c0eb001612c408e800d00060064350852b01e205641be83010389002e00180010032002c6f780311bc600ac6ef81a307a20e1c6fb8deb0a4e1974264849d1b8201b40d8838306fa043c1468dbd0522374c01d80b11b9e064c0fa402b801637bc001869f05e600ac6e0849d013500ae34f83b30016006400086c9005600bc01e803f0862248c3368deb0112012c6e58de7087e07f400c8dd70002192c1478dd3011e0a543b0817f1bb5012e34f804b076e000400c86c9076610c4336802f03fa0bcc3508077045201fc13a8dcf052a23746e98ddb0fe636f201fc03d001600ac01781fd01d61a7c1d9841b1bde00c46f180191bae000432586c90d4236e401f866d1bf604cc21384c91bce124c2428dcb217201dc114827d1b9e0a3423f9086807f36e434f83b3083600646eb80010c961b2432e8439072642e40e7403d80161a7c36483b31bde00c46f180590032375c000864b0ce219ac6fb84270862379c6dc8295088e027c6ed817102f100be34f830b0be237da015c02f00da00aa017c69f0766006400086c9086203a2015c69f0d920ecc20d800b1bde00c400080190d4200ac85c807709aa09f42f380ec805736e400c8dd70002192c0e7400b80321a7c015802f00623d5c7c783b311620e4485a841b1c5642e400580571ded00c6001800100321b2424c80350a4e155c01f866c805f00ac001801907d200c401792031ead00be01583e90062000c0008927005d00d624c84c88063000c00080190d92155c3368fc1093200fa017c031000600ac000864b00c6480c0c08ed08057000c000864b003200ac01683e900620f5c7d08f4d00c60604763402d8d3e0ecc01680032352065a015c02b005e0004325806d00320f5c7a6803101660db40d8402f805a000c0cb8527007900ae20d80190d3e1a840178fa51e9a00d42188e2100a600ac12f8267043e3bba029c0191e9a07f410a81311ddd00d600c8f4d014a1b2400180010cda014c264849d1cfa0a4c7888209183a00d2029c00100321b243368f4d0d3e000c2948ec700a63e741c989230e2a42e47108e4f228a0a540a682150381014e00185291d8e14647d0800100321b243368f4d014a106c029864b087e43243d2817d006b0a547b5402f8d3e1b240298003000200641ee8035007a118c2948133005e086c7da844700ba017c77a405d9d9a00647a980010c961a7c35084d503fa017202fcecd00323d4c02980010c96085402ec05d00bd00be76680191ea61a7c1c989230e2a42e47138e531dea0a540a6802f1ee1017e14a8f70807b144c0014035800600044938fc0805b06641f683e11f05002e1108215014e168477e4003800600d4000864b00321b24036803d00160db487f80370706061c0d681090cd6017c2f380dd005a011c0598f5681bb393472b90b506ca4a6a02fc06d0d3e1a8401088952676052c72b400b8d4203240008035000600f434f800b0766017c0848101019f3e3c72680bb896a050a02fc0191e923e4c3508ec302d20dd402f8e4d020a14c40788f8e80bf1a84036800d005a0c240a081668017002c00086a108c603bc27280c8807b06c4018806d0c9600641b68383021202cc00c83ed1ead000e01a800b0002192c00c867f0d0a00f424284ab1e32017c001803100da) (ReplayFast.packedGroup 6 0x6c60d800d17760d5c0028d71003203cc6b6800b1536005c3ba878305e22ccc0d78fa319f1002e000861b0d9601fc0ab82c5011a10841ac918721dd001600080051abe187c74c8153001635b43148019000a357c0098a9b183600340508bba801700142348d5e800b001400d8c1a800717440014005800a1f5c0a98019001635b40c88a9b0ba20072005c005215617440058a9b002215941d58cf8802315640d381af0041002e00c800b034e143a005c01900fe18542af8539031500162e8800102a60064002800b003a24bc7608d6d081e4344709400b8036002c0008c1b16660b3c54d8153001a2eec07282491ad9001600d8c1b02a60e9400f8243000a2a6c0088b33001228040d5871d25fa4aea008cebf0f8200343d092451775001600f82430fda001400d8c1b02a6006400e80111ada103c3038257004618b40ba80250c7e039c0a482c101e9009600c8011081e434403f83a502a6069c0288c910aca1f043d0802517760b441ab880306822ccc09080df02bd009600086b9017a02fc065815e8047054c00d8c1b102a008a00fc3a50fda054c00c8025153601fc311801d04fa35b414c801f0cad009600d8c1b102a054c0338d6d0c2a007c011c11f01b1008608d8b32800b0e940a9845321624b1c32a80711ada18940028174803f189431680d08037000400c81e724c6357a00ac01501e90066006839909fd005600a800b8012002a00ac2f1001a002403689c6801701b45004003803a01ea000c01b0056000400c869f0d92000c3368015001601142c0802d23de049c7d683d91f8d0056001801b0962000400c83e503620e0c411810d0129002e01580190d92000c33686a11f163e647a480210ca243fc0434003801a006c00086a1002a000c0cf803b0362032426180bb004a3934761810306ea39e40058b8306020a447864015803612c400080190cfe1a1400f801503620e0c87f8b60803f000400d802b00321a7c341867f0d9201141d983b7112e007c021870b0b6619ac0dd812702ea0a8c7ef401f8d3e0ecc00d802b0032008c00f800f1e9a04cc1ef802d1ebd008e00d802b00323bbc1ef8efd005a04cc0074015803600ac00080190d423e0c1ef8f97005a008487f8015045e179c786807d0b0e3e62010c01b00020064350804701e239cc726401f801a00ac00080190d3e1b24350804507660edc47588970502003c87f813300d6036c03a401b8002006c085802b00321b2400f866b000219b400d8103230e1a7c34186a11eae3bdc72b800d05da041c768838306ea06c407e8af51f1e024c09583b2803f006c0008019003e00b4001810702160e0c0d88f8e803f006c000810b0056000400c869f0d0619fc3508fd700463d5a00dc02b0002006434f86830cfe1a8400d8fd71eae007c01080239fa6049c32785b10b66000c0218f8f1dee156c05c4021803e006c74380191eae00ac7eb80010d3e1a1c35085f5005a17ac117804d00063c6c7c78301036206cc05786511f81007e015801b00323d5c74380010d92192c335866d230e3bdc01981fd045e3c6c7ae806122d61d748de8e2b11d63e3c0d8836d055a020200dc02f005600643648021003619ac00f802b23de0064364866b00021a7c0938fdf1d1a3d7c7e38fad088a015432880ad07a23e5c1d981130836044476b802902ca02c40b188db02d5007e293846a80370084017802b0002006434f86870d9216f4016864b0cda461c2938111235200cc264811303fa08bc0308a370bce4ca401183b7003610ac0b0801f03623bb200dc69f076e00b400086c90056461c341860900d6006c096806f06d600c200dc02b0d921a0c304806b08760064000895501060a34018801b02a900c652381b11ecd008e000802b00321b24336845300b61a7c34186a10d0a225c035817500460e8c1d283fb0f2e42ac2dc80fc8047008c00c86870d9210ac14081610272048c0a880c4805b00ac0164021805e00ac00080190d3e1a0c33f86870d921a8401a87f71b8a4cac24c85270c1210d433690ff00760084410831300d60e9c7c58f990ca2021a010c02b000219fc3ca8043006245540104031803243fc364843500561a0c304869f0d0e1a840268085074e03347c3402f8056006436480310cd600bc00086a1006e044c7eb8f571fa6193c0d98086806f00ac00c86c90cd6114c000869f0d0619fc3508383010e00540d880fd022e01842e880711f2e04942c085b0806300048c38033045e00ac00c803700623b9477f8ef71cce3be476e8e4102260c040b98451007a3ad201bc67f00020064342810d02220e0c2558fcf0a6201e2018c001005e461c0198061045e07f401b88eb0062044c7438fcf1f1e395c78d830102e606c41b68508806300bc00091870066018401b88eb006208bc01580190d420e0c01d807d0362045c7cc8f0d1cf23e4c7268ec30c6e0c040b9803d8152060a01bc69f0002461c01980310bd6192c0fe802b003200dc089838302c2007c1d9858102663c64264401f8076007c0d88e1e807700640d88f48803f124c20d80d5003d00de34f8001230e00cc01885eb0c9607f401580191fae3d5c7438fcf1c56114402a817300c900ce000915522260086364801905021a7c350800d00da008400a80f71352284c05586050d4500c6000802f00561a0c33f8687045e01342f385bb077a))) (q (ReplayFast.packedGroup 4 0x740458041039a0082003c18f000e0064097801d001d001e004806d004a004c00c8007001d004e004800b89d600b2002c009005d000e03680288003000430a801e800300041468005050e3a0427084df007900060098259000a138426f803100421b1400080730016008c001803c8027004c16c80168027004c6514007800e05ba019c00509be00da00ac015007500be036802e804f01b40194021801a00d401081c900da0c640138009052d002e005813a8087002c070403f8016291a01ec00b195900ee0058b028073002c570403780162c5201ac00b17b500ce0058a248063002c692402f801626f2016c00b13bd00ae00589768053002c4d4402780162872012c00b13d9008e0058d208043002c00280a304f249a200fc00b00f6498c09d401d8012012200dc2e9031d005e13c818e802b1384002400180023b6a009c001053900460008e988017067c01384df000b001400c800d002a054c0058011259a061c5dc801300723da45db401384d6162c5d940118016002418e8019259a00341358b2b00221b140058009001a09ac5958a2715f613ac584401180122cc400c809d1466054c56d82d106ae0104048400b80da05741788986800b481c00c80051ae2002c06b8d5e8017002c639800d17760c6418f8b3300122802005c00102a6) (q (ReplayFast.packedGroup 1 0x6008800125d60052001c0330012000c0198009000e01b40058024800f0cc4019803f001e1b9400780070012009c02182d100120cc40368c170056) (ReplayFast.packedGroup 0 0x1e333c00c800d0036000c00080050071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42035 : (runProg 6 (evenMask 217) (s42035,get4 s42035 0) p42035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h87 h94 h100 h106 h109 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s42035 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,Z6876,(R u1 Z4 1)⟩,⟨(R u28 Z972 28),(R (R Z5170 u109 109) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1879,(R (R Z5543 u106 106) u109 109),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z6032,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4906,Z7817,(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1128 u94 94),(R Z5271 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u46 Z2154 46),(R Z5637 u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2950 121),Z6212,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z573 76),Z5006,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1349 28),Z5370,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2415,(R Z5770 u106 106),Z2415,Z2415⟩,⟨Z3373,Z6400,Z3373,Z3373⟩⟩,⟨⟨Z782,Z5077,Z782,Z782⟩,⟨(R (R Z1656 u94 94) u128 128),Z5440,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2625,Z5843,Z2625,Z2625⟩,⟨Z3610,Z6600,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4121,Z6898,(R u65 Z31 65)⟩,⟨Z989,(R Z5190 u124 124),Z989,Z989⟩,⟨Z1928,Z5569,Z1928,Z1928⟩,⟨(R u126 Z2816 126),Z6074,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4929 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,Z5293,Z1197,Z1197⟩,⟨Z2226,(R (R Z5709 u106 106) u109 109),Z2226,Z2226⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6260,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,Z5022,Z599,Z599⟩,⟨(R u28 Z1401 28),Z5386,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u46 Z2469 46),(R (R Z5786 u106 106) u124 124),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3428,Z6442,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z854 65),Z5096,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R Z5471 u106 106) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,(R Z5861 u127 127),Z2649,Z2649⟩,⟨Z3666,Z6634,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4255,Z7551,(R u65 Z63 65)⟩,⟨(R Z1022 u92 92),Z5211,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1984 7),Z5602,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2852,Z6114,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z422 65),Z4955,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1219,Z5314,Z1219,Z1219⟩,⟨Z2254,Z5732,Z2254,Z2254⟩,⟨(R (R Z3092 u58 58) u64 64),Z6316,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z652,Z5039,Z652,Z652⟩,⟨(R Z1473 u61 61),(R Z5402 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2516 57),(R Z5809 u124 124),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3506,Z6488,Z3506,Z3506⟩⟩,⟨⟨Z901,Z5116,Z901,Z901⟩,⟨(R u36 Z1773 36),Z5490,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2668,Z5962,Z2668,Z2668⟩,⟨Z3775,Z6674,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4453,Z7772,(R u76 Z181 76)⟩,⟨Z1077,(R Z5239 u109 109),Z1077,Z1077⟩,⟨Z2054,Z5621,Z2054,Z2054⟩,⟨Z2914,Z6168,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z477 76),(R Z4978 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R Z5338 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5754 u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3322,Z6354,Z3322,Z3322⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5057,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1579 u23 23),Z5420,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R Z2584 u58 58),(R (R Z5827 u109 109) u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3550,Z6528,Z3550,Z3550⟩⟩,⟨⟨Z917,(R Z5148 u106 106),Z917,Z917⟩,⟨(R u36 Z1827 36),(R Z5507 u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2686 36),Z6000,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3821,Z6712,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3863,Z6885,(R u1 Z10 1)⟩,⟨Z976,Z5175,Z976,Z976⟩,⟨Z1894,(R (R Z5550 u106 106) u127 127),Z1894,Z1894⟩,⟨Z2766,Z6042,Z2766,Z2766⟩⟩,⟨⟨(R Z298 u69 69),Z4912,Z7828,(R Z298 u69 69)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5277 u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2194,(R Z5641 u124 124),Z2194,Z2194⟩,⟨(R u121 Z2954 121),Z6220,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5010 u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1384,(R (R Z5374 u106 106) u109 109),Z1384,Z1384⟩,⟨Z2425,(R Z5774 u106 106),Z2425,Z2425⟩,⟨Z3384,Z6414,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z797 76),Z5081,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),(R Z5456 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,(R Z5848 u124 124),Z2634,Z2634⟩,⟨Z3615,Z6608,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z4139,Z7032,Z35⟩,⟨Z1000,Z5194,Z1000,Z1000⟩,⟨Z1953,Z5578,Z1953,Z1953⟩,⟨Z2827,Z6084,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),(R Z4935 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,Z5299,Z1202,Z1202⟩,⟨Z2236,(R Z5713 u106 106),Z2236,Z2236⟩,⟨(R u57 Z3021 57),Z6272,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z5026,Z615,Z615⟩,⟨(R u28 Z1409 28),(R Z5390 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2487,(R Z5790 u109 109),Z2487,Z2487⟩,⟨Z3447,Z6450,Z3447,Z3447⟩⟩,⟨⟨Z875,(R Z5100 u124 124),Z875,Z875⟩,⟨(R u36 Z1724 36),Z5476,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2656,(R Z5865 u127 127),Z2656,Z2656⟩,⟨Z3708,Z6642,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4307 u124 124),Z7628,(R u65 Z67 65)⟩,⟨(R Z1044 u23 23),Z5218,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1992 7),(R (R Z5609 u106 106) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6128,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4959,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1234 u72 72),(R Z5319 u109 109),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z5736 u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u126 Z3204 126),Z6324,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u46 Z659 46),Z5044,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1499,(R Z5406 u124 124),Z1499,Z1499⟩,⟨(R u121 Z2538 121),(R Z5814 u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3522,Z6502,Z3522,Z3522⟩⟩,⟨⟨Z905,Z5120,Z905,Z905⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5495,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u36 Z2674 36),Z5972,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3782,Z6684,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4557 u106 106) u109 109),Z7791,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5245 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5625 u109 109),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R Z2925 u128 128),Z6180,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4983 u109 109),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1288,(R Z5344 u109 109),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5758 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3326,Z6366,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),Z5062,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u87 Z1590 87),Z5426,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2596,(R (R Z5831 u109 109) u127 127),Z2596,Z2596⟩,⟨Z3581,Z6572,Z3581,Z3581⟩⟩,⟨⟨(R Z942 u23 23),(R Z5153 u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u36 Z1831 36),(R Z5513 u109 109),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2705,Z6008,Z2705,Z2705⟩,⟨Z3825,Z6816,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,Z6889,(R u1 Z14 1)⟩,⟨Z980,Z5180,Z980,Z980⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5557 u124 124),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u126 Z2800 126),Z6050,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4917,Z7849,(R u7 Z306 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5284 u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2210,(R Z5645 u124 124),Z2210,Z2210⟩,⟨(R u121 Z2958 121),Z6230,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z5014 u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1390 u92 92),(R Z5378 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z5778 u106 106) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3390,Z6422,Z3390,Z3390⟩⟩,⟨⟨Z811,Z5085,Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5463 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2640,(R (R Z5852 u124 124) u127 127),Z2640,Z2640⟩,⟨Z3647,Z6616,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4183 u124 124),Z7261,(R u1 Z39 1)⟩,⟨Z1008,Z5199,Z1008,Z1008⟩,⟨Z1963,(R Z5582 u124 124),Z1963,Z1963⟩,⟨Z2836,Z6092,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z389 1),Z4941,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u23 23),(R Z5305 u124 124),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2242,(R Z5717 u109 109),Z2242,Z2242⟩,⟨(R u57 Z3031 57),Z6288,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z624,(R Z5030 u109 109),Z624,Z624⟩,⟨Z1447,(R Z5394 u109 109),Z1447,Z1447⟩,⟨(R (R Z2503 u110 110) u128 128),Z5796,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3472,Z6464,Z3472,Z3472⟩⟩,⟨⟨Z885,Z5106,Z885,Z885⟩,⟨Z1757,(R Z5481 u109 109),Z1757,Z1757⟩,⟨Z2660,(R Z5869 u124 124),Z2660,Z2660⟩,⟨Z3722,Z6650,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4339 u109 109),Z7683,(R u65 Z71 65)⟩,⟨(R u87 Z1051 87),Z5224,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1997 7),(R Z5613 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z6148,Z2888,Z2888⟩⟩,⟨⟨Z450,Z4963,Z450,Z450⟩,⟨(R u57 Z1248 57),Z5323,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2300 46),(R Z5741 u124 124),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6334,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z679,Z5048,Z679,Z679⟩,⟨Z1560,(R Z5410 u124 124),Z1560,Z1560⟩,⟨(R u121 Z2547 121),(R Z5818 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,Z6512,Z3528,Z3528⟩⟩,⟨⟨Z909,Z5124,Z909,Z909⟩,⟨(R u36 Z1819 36),Z5499,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2678 36),Z5980,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3787,Z6692,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z267,(R Z4631 u109 109),Z7798,Z267⟩,⟨Z1103,Z5263,Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z5629 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2930 u128 128),Z6190,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z4987,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1322,Z5348,Z1322,Z1322⟩,⟨Z2401,(R (R Z5762 u106 106) u109 109),Z2401,Z2401⟩,⟨Z3335,Z6376,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),Z5068,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1612 28),Z5432,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2608,(R (R Z5835 u109 109) u124 124),Z2608,Z2608⟩,⟨Z3589,Z6582,Z3589,Z3589⟩⟩,⟨⟨(R u87 Z950 87),Z5161,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u36 Z1835 36),Z5517,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2716 u100 100) u124 124),Z6016,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3829,Z6856,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,Z6894,(R u1 Z18 1)⟩,⟨(R u28 Z984 28),(R Z5185 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z5563 u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u126 Z2809 126),Z6058,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4923,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1182,(R Z5288 u109 109),Z1182,Z1182⟩,⟨Z2220,(R Z5649 u127 127),Z2220,Z2220⟩,⟨(R u121 Z2962 121),Z6240,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5018 u106 106),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1395 28),(R Z5382 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2454,(R (R Z5782 u106 106) u127 127),Z2454,Z2454⟩,⟨Z3422,Z6432,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z828 1),(R Z5092 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),(R Z5467 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z5856 u127 127),Z2645,Z2645⟩,⟨Z3656,Z6626,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4201,Z7473,(R u1 Z43 1)⟩,⟨(R Z1017 u92 92),(R Z5206 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1974 u110 110),(R (R Z5586 u124 124) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2848 u23 23),Z6104,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u1 Z405 1),Z4945,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u87 Z1212 87),(R Z5309 u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u36 Z2247 36),(R Z5727 u109 109),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u121 Z3059 121),Z6300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z5034 u109 109) u124 124),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5398,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,(R Z5800 u124 124),Z2507,Z2507⟩,⟨Z3500,Z6474,Z3500,Z3500⟩⟩,⟨⟨Z894,Z5111,Z894,Z894⟩,⟨(R Z1763 u106 106),(R Z5485 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2664,Z5954,Z2664,Z2664⟩,⟨Z3754,Z6660,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4389 u109 109),Z7728,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1058,(R Z5233 u124 124),Z1058,Z1058⟩,⟨(R u36 Z2041 36),(R Z5617 u109 109),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6160,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4969 u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5330 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2313,(R Z5748 u124 124),Z2313,Z2313⟩,⟨Z3317,Z6344,Z3317,Z3317⟩⟩,⟨⟨(R Z699 u94 94),(R Z5052 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1569,(R Z5415 u124 124),Z1569,Z1569⟩,⟨Z2560,(R (R Z5822 u109 109) u127 127),Z2560,Z2560⟩,⟨Z3545,Z6520,Z3545,Z3545⟩⟩,⟨⟨Z913,Z5141,Z913,Z913⟩,⟨(R u36 Z1823 36),Z5503,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2682 36),Z5988,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3805,Z6700,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z290,Z4693,Z7808,Z290⟩,⟨(R Z1123 u94 94),(R Z5267 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u46 Z2137 46),Z5633,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z2945 57),Z6202,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z5002 u106 106),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5363 u106 106),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2409,(R (R (R Z5766 u106 106) u109 109) u124 124),Z2409,Z2409⟩,⟨Z3353,Z6390,Z3353,Z3353⟩⟩,⟨⟨Z762,(R Z5072 u127 127),Z762,Z762⟩,⟨Z1640,Z5436,Z1640,Z1640⟩,⟨Z2613,Z5839,Z2613,Z2613⟩,⟨Z3596,Z6592,Z3596,Z3596⟩⟩,⟨⟨(R u87 Z961 87),(R Z5165 u109 109),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u36 Z1843 36),(R Z5532 u106 106),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2735,Z6024,Z2735,Z2735⟩,⟨Z3835,Z6864,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,Z6879,(R u1 Z5 1)⟩,⟨Z973,(R (R Z5171 u109 109) u127 127),Z973,Z973⟩,⟨Z1885,(R Z5544 u106 106),Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),Z6036,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4908,Z7823,(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5274 u106 106),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2160 u58 58),Z5638,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2951 121),Z6214,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z574 76),Z5007,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1358,(R Z5371 u124 124),Z1358,Z1358⟩,⟨Z2417,(R Z5771 u106 106),Z2417,Z2417⟩,⟨Z3375,Z6404,Z3375,Z3375⟩⟩,⟨⟨(R Z783 u12 12),(R Z5078 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5441 u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2626,Z5844,Z2626,Z2626⟩,⟨Z3611,Z6602,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4123,Z6899,(R u65 Z32 65)⟩,⟨(R u28 Z990 28),(R Z5191 u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1931,(R Z5575 u124 124),Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z6076,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4931,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,Z5295,Z1198,Z1198⟩,⟨Z2230,(R Z5710 u106 106),Z2230,Z2230⟩,⟨Z3018,Z6262,Z3018,Z3018⟩⟩,⟨⟨Z602,Z5023,Z602,Z602⟩,⟨(R u28 Z1403 28),Z5387,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2472,(R (R Z5787 u106 106) u127 127),Z2472,Z2472⟩,⟨Z3443,Z6444,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),Z5097,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R (R Z5472 u106 106) u127 127),Z1706,Z1706⟩,⟨Z2651,(R (R Z5862 u124 124) u127 127),Z2651,Z2651⟩,⟨Z3668,Z6636,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4263,Z7562,(R u65 Z64 65)⟩,⟨Z1023,(R Z5212 u106 106),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z5603,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u87 Z2855 87),Z6120,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4956 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1221,Z5316,Z1221,Z1221⟩,⟨(R u36 Z2256 36),Z5733,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6318,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z653,(R Z5040 u124 124),Z653,Z653⟩,⟨(R Z1495 u94 94),Z5403,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2518 57),(R Z5810 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z6490,Z3517,Z3517⟩⟩,⟨⟨Z902,(R Z5117 u106 106),Z902,Z902⟩,⟨Z1791,(R Z5492 u124 124),Z1791,Z1791⟩,⟨(R u36 Z2669 36),Z5964,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3776,Z6678,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4457,Z7777,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1079,Z5240,Z1079,Z1079⟩,⟨Z2070,Z5622,Z2070,Z2070⟩,⟨Z2916,Z6172,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z478 76),Z4980,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),Z5341,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5755 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3323,Z6356,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),Z5058,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,(R Z5421 u106 106),Z1580,Z1580⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5828 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3563,Z6530,Z3563,Z3563⟩⟩,⟨⟨Z926,(R (R Z5149 u106 106) u109 109),Z926,Z926⟩,⟨(R u36 Z1828 36),(R (R Z5508 u124 124) u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2693,Z6002,Z2693,Z2693⟩,⟨Z3822,Z6713,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,Z6886,(R u1 Z11 1)⟩,⟨Z977,(R Z5176 u124 124),Z977,Z977⟩,⟨Z1895,(R Z5551 u109 109),Z1895,Z1895⟩,⟨Z2767,Z6044,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z302 7),(R Z4913 u109 109),Z7837,(R u7 Z302 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5280,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2196,(R Z5642 u127 127),Z2196,Z2196⟩,⟨(R u121 Z2955 121),Z6224,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z5011 u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1386,(R Z5375 u106 106),Z1386,Z1386⟩,⟨Z2426,(R Z5775 u106 106),Z2426,Z2426⟩,⟨Z3385,Z6416,Z3385,Z3385⟩⟩,⟨⟨Z800,Z5082,Z800,Z800⟩,⟨(R u1 Z1672 1),Z5457,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R Z5849 u127 127),Z2635,Z2635⟩,⟨Z3619,Z6610,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4173,Z7168,(R u1 Z36 1)⟩,⟨Z1002,Z5195,Z1002,Z1002⟩,⟨Z1954,(R Z5579 u124 124),Z1954,Z1954⟩,⟨Z2828,Z6086,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z343 7),(R Z4936 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u23 23),(R Z5301 u124 124),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2238,(R Z5714 u106 106),Z2238,Z2238⟩,⟨(R u57 Z3022 57),Z6276,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R Z5027 u124 124),Z620,Z620⟩,⟨(R u28 Z1412 28),(R Z5391 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2489,(R Z5793 u109 109),Z2489,Z2489⟩,⟨Z3469,Z6452,Z3469,Z3469⟩⟩,⟨⟨Z877,(R Z5101 u127 127),Z877,Z877⟩,⟨(R u36 Z1726 36),Z5477,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2657,(R Z5866 u124 124),Z2657,Z2657⟩,⟨Z3713,Z6644,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4313,Z7656,(R u65 Z68 65)⟩,⟨(R Z1046 u23 23),(R Z5220 u124 124),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1993 7),(R Z5610 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z6136,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),Z4960,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5320,Z1235,Z1235⟩,⟨(R u46 Z2296 46),(R Z5737 u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6328,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u46 Z661 46),(R Z5045 u124 124),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1553,(R Z5407 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z5815 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z6504,Z3524,Z3524⟩⟩,⟨⟨Z906,Z5121,Z906,Z906⟩,⟨(R (R Z1815 u67 67) u100 100),Z5496,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2675,Z5974,Z2675,Z2675⟩,⟨Z3783,Z6686,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4559 u106 106) u109 109),Z7792,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5246 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5626 u109 109),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R Z2926 u128 128),Z6182,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z493,Z4984,Z493,Z493⟩,⟨(R u28 Z1290 28),Z5345,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5759 u106 106) u124 124),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3328,Z6368,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R Z5063 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5427,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2599,(R Z5832 u109 109),Z2599,Z2599⟩,⟨Z3583,Z6574,Z3583,Z3583⟩⟩,⟨⟨(R Z943 u23 23),(R Z5154 u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u36 Z1832 36),Z5514,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2713 u100 100) u124 124),Z6010,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,⟨Z3826,Z6848,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,Z6890,(R u1 Z15 1)⟩,⟨(R u28 Z981 28),(R Z5181 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5559 u109 109),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u126 Z2803 126),Z6052,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4918,Z7850,(R u7 Z308 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5285 u109 109),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2212,(R Z5646 u127 127),Z2212,Z2212⟩,⟨(R u121 Z2959 121),Z6232,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z5015 u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1391 u92 92),(R Z5379 u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z5779 u106 106),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3412,Z6424,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z5086 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5464 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,Z5853,Z2642,Z2642⟩,⟨Z3649,Z6618,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4185 u127 127),Z7437,(R u1 Z40 1)⟩,⟨Z1009,(R Z5200 u109 109),Z1009,Z1009⟩,⟨Z1969,(R Z5583 u127 127),Z1969,Z1969⟩,⟨Z2837,Z6094,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z392 1),(R Z4942 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u23 23),(R Z5306 u127 127),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2243,(R Z5723 u124 124),Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z6292,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,(R Z5031 u109 109),Z625,Z625⟩,⟨Z1458,(R (R Z5395 u109 109) u124 124),Z1458,Z1458⟩,⟨(R (R Z2504 u110 110) u128 128),Z5797,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3473,Z6466,Z3473,Z3473⟩⟩,⟨⟨Z887,(R Z5107 u109 109),Z887,Z887⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5482 u109 109),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2661,(R Z5870 u127 127),Z2661,Z2661⟩,⟨Z3741,Z6652,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4363 u124 124),Z7701,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 Z1053 87),(R Z5227 u109 109),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2030,(R Z5614 u106 106),Z2030,Z2030⟩,⟨Z2897,Z6150,Z2897,Z2897⟩⟩,⟨⟨Z459,(R Z4964 u124 124),Z459,Z459⟩,⟨(R u57 Z1253 57),Z5324,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2304 46),Z5743,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6336,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z680,(R Z5049 u124 124),Z680,Z680⟩,⟨Z1563,(R Z5411 u127 127),Z1563,Z1563⟩,⟨(R u121 Z2548 121),(R Z5819 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z6514,Z3530,Z3530⟩⟩,⟨⟨Z910,(R Z5125 u124 124),Z910,Z910⟩,⟨(R u36 Z1820 36),Z5500,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2679,Z5982,Z2679,Z2679⟩,⟨Z3789,Z6694,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z268,(R Z4633 u109 109),Z7799,Z268⟩,⟨Z1105,Z5264,Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R (R Z5630 u109 109) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z6192,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4988,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5349,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2402,(R (R Z5763 u106 106) u109 109),Z2402,Z2402⟩,⟨Z3341,Z6380,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),Z5069,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z5433 u106 106),Z1614,Z1614⟩,⟨Z2610,(R (R Z5836 u109 109) u127 127),Z2610,Z2610⟩,⟨Z3591,Z6584,Z3591,Z3591⟩⟩,⟨⟨Z952,Z5162,Z952,Z952⟩,⟨(R u36 Z1836 36),Z5518,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2717 u100 100) u124 124),Z6018,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,⟨Z3830,Z6858,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z6895,(R u65 Z21 65)⟩,⟨(R u28 Z985 28),Z5187,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1924,(R (R Z5564 u109 109) u124 124),Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z6060,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4924,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,(R (R Z5290 u109 109) u124 124),Z1193,Z1193⟩,⟨Z2221,(R Z5650 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2963 121),Z6244,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5019 u106 106) u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1396 28),Z5383,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2459,(R Z5783 u106 106),Z2459,Z2459⟩,⟨Z3424,Z6434,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),Z5093,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5468 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z5857,Z2646,Z2646⟩,⟨Z3661,Z6628,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4221 u109 109),Z7493,(R u1 Z44 1)⟩,⟨(R Z1018 u92 92),(R Z5207 u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1975 u110 110),(R Z5598 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2849 u23 23),Z6108,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u65 Z415 65),Z4946,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1213 87),(R Z5310 u124 124),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2248,(R Z5729 u109 109),Z2248,Z2248⟩,⟨(R u121 Z3060 121),Z6304,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5035 u109 109) u127 127),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5399,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z5801 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z6476,Z3501,Z3501⟩⟩,⟨⟨Z895,Z5112,Z895,Z895⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5486 u109 109) u124 124),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2665,Z5956,Z2665,Z2665⟩,⟨Z3756,Z6664,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,Z4405,Z7729,Z141⟩,⟨Z1067,(R Z5234 u127 127),Z1067,Z1067⟩,⟨(R u36 Z2042 36),Z5618,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6162,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4971 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),(R Z5332 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2321 u61 61),(R Z5750 u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3318,Z6348,Z3318,Z3318⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5053 u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1574 u23 23),(R Z5416 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2576,(R Z5824 u109 109),Z2576,Z2576⟩,⟨Z3546,Z6522,Z3546,Z3546⟩⟩,⟨⟨Z914,Z5142,Z914,Z914⟩,⟨(R u36 Z1824 36),(R Z5504 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2683 36),Z5994,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3806,Z6702,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z291,Z4709,Z7810,Z291⟩,⟨(R Z1124 u94 94),(R Z5268 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u46 Z2143 46),Z5634,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z2946 57),Z6204,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z529 76),Z5003,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1341,(R Z5365 u109 109),Z1341,Z1341⟩,⟨Z2411,(R (R (R Z5767 u106 106) u109 109) u127 127),Z2411,Z2411⟩,⟨Z3355,Z6392,Z3355,Z3355⟩⟩,⟨⟨Z774,Z5073,Z774,Z774⟩,⟨(R (R Z1653 u92 92) u94 94),Z5437,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2619,Z5840,Z2619,Z2619⟩,⟨Z3606,Z6594,Z3606,Z3606⟩⟩,⟨⟨(R Z967 u67 67),(R Z5167 u109 109),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u36 Z1844 36),(R Z5534 u109 109),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2738,Z6026,Z2738,Z2738⟩,⟨Z3837,Z6865,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,Z6883,(R u1 Z6 1)⟩,⟨Z974,Z5172,Z974,Z974⟩,⟨Z1888,(R Z5545 u106 106),Z1888,Z1888⟩,⟨Z2757,Z6038,Z2757,Z2757⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4910,Z7825,(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5275 u106 106) u124 124),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2189,Z5639,Z2189,Z2189⟩,⟨(R u121 Z2952 121),Z6216,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z576 76),Z5008,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1379,(R Z5372 u127 127),Z1379,Z1379⟩,⟨Z2420,(R (R Z5772 u106 106) u124 124),Z2420,Z2420⟩,⟨Z3378,Z6406,Z3378,Z3378⟩⟩,⟨⟨(R Z784 u12 12),Z5079,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1659,(R Z5442 u127 127),Z1659,Z1659⟩,⟨Z2631,(R Z5846 u127 127),Z2631,Z2631⟩,⟨Z3612,Z6604,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4127,Z6900,(R u65 Z33 65)⟩,⟨Z997,(R (R Z5192 u124 124) u127 127),Z997,Z997⟩,⟨Z1937,(R Z5576 u127 127),Z1937,Z1937⟩,⟨Z2825,Z6080,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4932,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1200,(R Z5296 u124 124),Z1200,Z1200⟩,⟨Z2233,(R Z5711 u106 106),Z2233,Z2233⟩,⟨(R u57 Z3019 57),Z6264,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z606,Z5024,Z606,Z606⟩,⟨(R u28 Z1405 28),(R Z5388 u124 124),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2479 u64 64),(R (R (R Z5788 u106 106) u124 124) u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3445,Z6446,Z3445,Z3445⟩⟩,⟨⟨Z859,Z5098,Z859,Z859⟩,⟨Z1712,(R Z5473 u109 109),Z1712,Z1712⟩,⟨Z2652,Z5863,Z2652,Z2652⟩,⟨Z3689,Z6638,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4275 u106 106),Z7601,(R u65 Z65 65)⟩,⟨Z1032,(R Z5214 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z5606 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u87 Z2858 87),Z6124,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u65 Z427 65),Z4957,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,(R Z5317 u106 106),Z1223,Z1223⟩,⟨(R u36 Z2259 36),Z5734,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6320,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z654,(R Z5041 u127 127),Z654,Z654⟩,⟨(R Z1496 u94 94),Z5404,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2522 57),(R Z5812 u124 124),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3519,Z6492,Z3519,Z3519⟩⟩,⟨⟨Z903,Z5118,Z903,Z903⟩,⟨Z1805,(R Z5493 u127 127),Z1805,Z1805⟩,⟨Z2671,Z5968,Z2671,Z2671⟩,⟨Z3778,Z6680,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4461 u124 124),Z7783,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5242,Z1082,Z1082⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5623 u124 124),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2920,Z6176,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z480 76),(R Z4981 u106 106),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1279 121),(R Z5342 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5756 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3324,Z6358,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z710 7),Z5059,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u87 Z1581 87),(R Z5423 u109 109),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5829 u109 109),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3564,Z6532,Z3564,Z3564⟩⟩,⟨⟨(R Z938 u23 23),(R Z5150 u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u36 Z1829 36),Z5510,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2696,Z6004,Z2696,Z2696⟩,⟨Z3823,Z6793,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z6887,(R u1 Z12 1)⟩,⟨(R u28 Z978 28),Z5178,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1897,Z5553,Z1897,Z1897⟩,⟨Z2770,Z6046,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z303 7),Z4914,Z7844,(R u7 Z303 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5282,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2198,Z5643,Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z6226,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z5012 u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1388 u92 92),(R Z5376 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2427,(R Z5776 u106 106),Z2427,Z2427⟩,⟨Z3386,Z6418,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z803 76),Z5083,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1675 1),Z5460,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2637,(R Z5850 u124 124),Z2637,Z2637⟩,⟨Z3620,Z6612,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4177,Z7207,(R u1 Z37 1)⟩,⟨Z1003,Z5197,Z1003,Z1003⟩,⟨Z1957,(R Z5580 u127 127),Z1957,Z1957⟩,⟨Z2830,Z6088,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z344 7),Z4937,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1204 u23 23),Z5303,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z2239,(R (R Z5715 u106 106) u124 124),Z2239,Z2239⟩,⟨(R u57 Z3029 57),Z6280,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,(R Z5028 u127 127),Z621,Z621⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5392 u109 109),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2498,(R (R Z5794 u109 109) u124 124),Z2498,Z2498⟩,⟨Z3470,Z6458,Z3470,Z3470⟩⟩,⟨⟨Z879,Z5102,Z879,Z879⟩,⟨Z1729,(R Z5479 u124 124),Z1729,Z1729⟩,⟨Z2658,(R Z5867 u127 127),Z2658,Z2658⟩,⟨Z3716,Z6646,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4319,Z7659,(R u65 Z69 65)⟩,⟨(R Z1047 u23 23),(R Z5221 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1995 7),(R Z5611 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2884,Z6138,Z2884,Z2884⟩⟩,⟨⟨Z436,Z4961,Z436,Z436⟩,⟨(R u57 Z1239 57),Z5321,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2297 46),Z5738,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3228,Z6330,Z3228,Z3228⟩⟩,⟨⟨Z663,(R Z5046 u127 127),Z663,Z663⟩,⟨Z1554,Z5408,Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R (R Z5816 u124 124) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3525,Z6506,Z3525,Z3525⟩⟩,⟨⟨Z907,Z5122,Z907,Z907⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5497 u124 124),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u36 Z2676 36),Z5976,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3784,Z6688,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z247,(R Z4571 u106 106),Z7793,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5258 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z5627 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2928 u128 128),Z6184,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4985,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1302 28),Z5346,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5760 u106 106) u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3331,Z6370,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z719 7),(R Z5065 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z5429 u124 124),Z1606,Z1606⟩,⟨Z2602,(R (R Z5833 u109 109) u124 124),Z2602,Z2602⟩,⟨Z3585,Z6576,Z3585,Z3585⟩⟩,⟨⟨Z945,(R (R Z5155 u106 106) u124 124),Z945,Z945⟩,⟨(R u36 Z1833 36),Z5515,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2714 u124 124),Z6012,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3827,Z6849,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,Z6892,(R u1 Z16 1)⟩,⟨Z982,(R Z5182 u127 127),Z982,Z982⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z5561 u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u126 Z2806 126),Z6054,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4919 u124 124),Z7851,(R u7 Z311 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5286 u109 109),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2213,Z5647,Z2213,Z2213⟩,⟨(R u121 Z2960 121),Z6234,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5016 u106 106),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1392 u92 92),(R (R Z5380 u106 106) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5780 u106 106),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3413,Z6428,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),(R Z5087 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R (R Z5465 u106 106) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,Z5854,Z2643,Z2643⟩,⟨Z3651,Z6620,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4187 u127 127),Z7440,(R u1 Z41 1)⟩,⟨Z1012,Z5203,Z1012,Z1012⟩,⟨(R Z1971 u110 110),(R Z5584 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2839,Z6096,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z398 1),Z4943,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1209 87),Z5307,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u36 Z2244 36),(R Z5724 u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u57 Z3034 57),Z6294,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z631,(R Z5032 u109 109),Z631,Z631⟩,⟨Z1461,(R (R Z5396 u109 109) u127 127),Z1461,Z1461⟩,⟨(R Z2505 u128 128),Z5798,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3489,Z6468,Z3489,Z3489⟩⟩,⟨⟨Z891,Z5109,Z891,Z891⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5483 u109 109),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2662,(R (R Z5871 u124 124) u127 127),Z2662,Z2662⟩,⟨Z3750,Z6654,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4369,Z7703,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z5230,Z1054,Z1054⟩,⟨(R u36 Z2036 36),(R (R Z5615 u106 106) u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6152,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z460,Z4966,Z460,Z460⟩,⟨(R u57 Z1254 57),(R Z5325 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2306,Z5744,Z2306,Z2306⟩,⟨(R (R Z3234 u61 61) u64 64),Z6340,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z683,(R Z5050 u127 127),Z683,Z683⟩,⟨Z1565,(R Z5413 u124 124),Z1565,Z1565⟩,⟨(R u121 Z2550 121),(R Z5820 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,Z6516,Z3531,Z3531⟩⟩,⟨⟨Z911,(R Z5126 u127 127),Z911,Z911⟩,⟨(R u36 Z1821 36),(R Z5501 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2680 36),Z5984,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3801,Z6696,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4643 u109 109) u124 124),Z7801,Z269⟩,⟨Z1108,Z5265,Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R (R Z5631 u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),Z6198,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z519,(R Z4989 u124 124),Z519,Z519⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5350 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2404,(R (R Z5764 u106 106) u109 109),Z2404,Z2404⟩,⟨Z3351,Z6382,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),Z5070,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1623 28),Z5434,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2611,(R (R (R Z5837 u109 109) u124 124) u127 127),Z2611,Z2611⟩,⟨Z3593,Z6586,Z3593,Z3593⟩⟩,⟨⟨(R u87 Z956 87),(R Z5163 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u36 Z1837 36),(R Z5519 u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2718 u100 100) u124 124),Z6020,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩,⟨Z3832,Z6859,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z6896,(R u65 Z22 65)⟩,⟨(R u28 Z987 28),(R Z5188 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1925,(R (R Z5565 u109 109) u127 127),Z1925,Z1925⟩,⟨(R u126 Z2813 126),Z6068,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4926,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1194,(R (R Z5291 u109 109) u127 127),Z1194,Z1194⟩,⟨Z2222,(R Z5651 u127 127),Z2222,Z2222⟩,⟨(R u121 Z2964 121),Z6248,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5020 u106 106) u127 127),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1398 28),Z5384,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2461,(R (R Z5784 u106 106) u124 124),Z2461,Z2461⟩,⟨Z3425,Z6436,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R Z5094 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5469 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,(R Z5859 u127 127),Z2647,Z2647⟩,⟨Z3663,Z6630,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4249 u127 127),Z7499,(R u1 Z45 1)⟩,⟨(R Z1020 u92 92),Z5208,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1976 u110 110),(R Z5600 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2850 u23 23),Z6110,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4950 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1215 87),(R Z5311 u127 127),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u36 Z2250 36),(R (R Z5730 u109 109) u124 124),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u28 Z3080 28),Z6306,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5036,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5400,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z5805 u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z6480,Z3503,Z3503⟩⟩,⟨⟨Z897,(R Z5113 u124 124),Z897,Z897⟩,⟨Z1765,(R (R Z5487 u109 109) u127 127),Z1765,Z1765⟩,⟨Z2666,Z5958,Z2666,Z2666⟩,⟨Z3762,Z6668,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4441,Z7769,(R u36 Z160 36)⟩,⟨(R Z1074 u69 69),(R Z5237 u106 106),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u36 Z2047 36),Z5619,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2910,Z6164,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z469 76),Z4975,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),Z5333,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5752 u124 124) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3319,Z6350,Z3319,Z3319⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5054 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1577 u23 23),(R (R Z5417 u124 124) u127 127),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5825 u109 109),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3547,Z6524,Z3547,Z3547⟩⟩,⟨⟨Z915,Z5144,Z915,Z915⟩,⟨(R u36 Z1825 36),(R Z5505 u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2684,Z5996,Z2684,Z2684⟩,⟨Z3809,Z6708,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z292,Z4904,Z7812,Z292⟩,⟨(R Z1126 u94 94),(R (R Z5269 u106 106) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u46 Z2149 46),Z5635,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6206,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z535,(R Z5004 u109 109),Z535,Z535⟩,⟨(R u28 Z1346 28),Z5367,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2412,(R Z5768 u106 106),Z2412,Z2412⟩,⟨Z3357,Z6394,Z3357,Z3357⟩⟩,⟨⟨(R Z779 u12 12),Z5074,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5438,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2620,(R Z5841 u124 124),Z2620,Z2620⟩,⟨Z3608,Z6596,Z3608,Z3608⟩⟩,⟨⟨Z970,(R Z5168 u109 109),Z970,Z970⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6028,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3854,Z6867,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,Z6884,(R u1 Z7 1)⟩,⟨(R u28 Z975 28),Z5174,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1893,(R (R Z5549 u106 106) u124 124),Z1893,Z1893⟩,⟨Z2764,Z6040,Z2764,Z2764⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4911 u106 106),Z7827,(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5276 u106 106) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2190,Z5640,Z2190,Z2190⟩,⟨(R u121 Z2953 121),Z6218,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z577 76),Z5009,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1381,(R Z5373 u106 106),Z1381,Z1381⟩,⟨Z2423,(R (R Z5773 u106 106) u127 127),Z2423,Z2423⟩,⟨Z3382,Z6408,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z796 76),(R Z5080 u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),(R Z5454 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z5847,Z2632,Z2632⟩,⟨Z3613,Z6606,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4131,Z7012,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z999,Z5193,Z999,Z999⟩,⟨Z1951,Z5577,Z1951,Z1951⟩,⟨Z2826,Z6082,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4933,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1201,(R Z5297 u127 127),Z1201,Z1201⟩,⟨Z2235,(R Z5712 u106 106),Z2235,Z2235⟩,⟨(R u57 Z3020 57),Z6268,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,Z5025,Z609,Z609⟩,⟨(R u28 Z1407 28),(R Z5389 u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2485,(R Z5789 u109 109),Z2485,Z2485⟩,⟨Z3446,Z6448,Z3446,Z3446⟩⟩,⟨⟨Z864,Z5099,Z864,Z864⟩,⟨(R u36 Z1723 36),Z5474,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2655,(R Z5864 u124 124),Z2655,Z2655⟩,⟨Z3696,Z6640,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4283 u109 109),Z7627,(R u65 Z66 65)⟩,⟨Z1041,Z5217,Z1041,Z1041⟩,⟨(R u7 Z1990 7),(R Z5608 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u87 Z2864 87),Z6126,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4958 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1226,Z5318,Z1226,Z1226⟩,⟨(R u76 Z2275 76),Z5735,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3197 126),Z6322,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,Z5042,Z657,Z657⟩,⟨(R Z1498 u94 94),Z5405,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2535 121),(R Z5813 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,Z6500,Z3521,Z3521⟩⟩,⟨⟨Z904,(R Z5119 u109 109),Z904,Z904⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5494,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u36 Z2672 36),Z5970,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3780,Z6682,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4463 u124 124),Z7787,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5243,Z1088,Z1088⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5624 u127 127),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2923,Z6178,Z2923,Z2923⟩⟩,⟨⟨Z483,Z4982,Z483,Z483⟩,⟨(R u121 Z1280 121),Z5343,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5757 u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3325,Z6360,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),Z5060,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u87 Z1584 87),Z5425,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2590,(R (R Z5830 u109 109) u124 124),Z2590,Z2590⟩,⟨Z3568,Z6570,Z3568,Z3568⟩⟩,⟨⟨(R Z940 u23 23),(R Z5151 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u36 Z1830 36),(R Z5511 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2699,Z6006,Z2699,Z2699⟩,⟨Z3824,Z6804,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,Z6888,(R u1 Z13 1)⟩,⟨(R u28 Z979 28),Z5179,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1903,Z5556,Z1903,Z1903⟩,⟨Z2771,Z6048,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z304 7),Z4915,Z7845,(R u7 Z304 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5283 u124 124),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2207,Z5644,Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z6228,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5013 u106 106) u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1389 u92 92),(R Z5377 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R Z5777 u106 106) u124 124),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3388,Z6420,Z3388,Z3388⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5084,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u1 Z1677 1),(R Z5462 u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2638,(R Z5851 u127 127),Z2638,Z2638⟩,⟨Z3645,Z6614,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4179,Z7223,(R u1 Z38 1)⟩,⟨Z1006,(R Z5198 u106 106),Z1006,Z1006⟩,⟨Z1962,Z5581,Z1962,Z1962⟩,⟨Z2833,Z6090,Z2833,Z2833⟩⟩,⟨⟨Z387,Z4939,Z387,Z387⟩,⟨(R Z1205 u23 23),Z5304,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2241,(R (R Z5716 u106 106) u127 127),Z2241,Z2241⟩,⟨(R u57 Z3030 57),Z6284,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z623,(R Z5029 u109 109),Z623,Z623⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5393 u109 109),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5795 u109 109) u127 127),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3471,Z6460,Z3471,Z3471⟩⟩,⟨⟨Z882,(R Z5105 u106 106),Z882,Z882⟩,⟨Z1744,(R Z5480 u127 127),Z1744,Z1744⟩,⟨Z2659,(R (R Z5868 u124 124) u127 127),Z2659,Z2659⟩,⟨Z3719,Z6648,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4331 u106 106),Z7682,(R u65 Z70 65)⟩,⟨(R Z1049 u23 23),Z5222,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1996 7),(R Z5612 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2885,Z6142,Z2885,Z2885⟩⟩,⟨⟨Z440,Z4962,Z440,Z440⟩,⟨(R u57 Z1242 57),Z5322,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2299 46),Z5740,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3231,Z6332,Z3231,Z3231⟩⟩,⟨⟨(R u46 Z670 46),Z5047,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1557,Z5409,Z1557,Z1557⟩,⟨(R u121 Z2544 121),(R Z5817 u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3527,Z6508,Z3527,Z3527⟩⟩,⟨⟨Z908,Z5123,Z908,Z908⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5498 u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2677,Z5978,Z2677,Z2677⟩,⟨Z3786,Z6690,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z259,Z4603,Z7796,Z259⟩,⟨(R (R Z1102 u30 30) u54 54),Z5262,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z5628 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2929 u128 128),Z6188,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4986,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5347,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5761 u106 106) u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3333,Z6374,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),Z5067,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1611 28),(R Z5430 u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2607,(R (R Z5834 u109 109) u127 127),Z2607,Z2607⟩,⟨Z3586,Z6580,Z3586,Z3586⟩⟩,⟨⟨(R u87 Z948 87),Z5158,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u36 Z1834 36),Z5516,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2715 u100 100),Z6014,(R Z2715 u100 100),(R Z2715 u100 100)⟩,⟨Z3828,Z6851,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,Z6893,(R u1 Z17 1)⟩,⟨Z983,Z5184,Z983,Z983⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5562 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u126 Z2807 126),Z6056,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4921,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 Z1177 87),(R Z5287 u109 109),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2214,(R Z5648 u124 124),Z2214,Z2214⟩,⟨(R u121 Z2961 121),Z6236,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5017 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,(R (R Z5381 u106 106) u127 127),Z1393,Z1393⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R Z5781 u106 106) u124 124),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3415,Z6430,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),Z5089,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5466 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,(R Z5855 u124 124),Z2644,Z2644⟩,⟨Z3653,Z6622,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4197,Z7457,(R u1 Z42 1)⟩,⟨Z1015,Z5204,Z1015,Z1015⟩,⟨(R Z1972 u110 110),(R Z5585 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2842,Z6100,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z404 1),(R Z4944 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u87 Z1210 87),(R Z5308 u124 124),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2245,(R Z5725 u109 109),Z2245,Z2245⟩,⟨(R u121 Z3058 121),Z6296,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5033 u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1464,Z5397,Z1464,Z1464⟩,⟨(R (R Z2506 u110 110) u128 128),Z5799,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3498,Z6472,Z3498,Z3498⟩⟩,⟨⟨Z892,Z5110,Z892,Z892⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5484 u109 109),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2663,(R (R Z5872 u124 124) u127 127),Z2663,Z2663⟩,⟨Z3752,Z6656,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4377,Z7723,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,Z5231,Z1056,Z1056⟩,⟨Z2038,(R (R Z5616 u106 106) u127 127),Z2038,Z2038⟩,⟨(R (R Z2900 u54 54) u64 64),Z6154,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4968,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5326 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,(R Z5745 u124 124),Z2310,Z2310⟩,⟨(R (R Z3235 u61 61) u64 64),Z6342,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z689,Z5051,Z689,Z689⟩,⟨Z1566,(R Z5414 u127 127),Z1566,Z1566⟩,⟨(R u121 Z2551 121),(R (R Z5821 u109 109) u124 124),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3534,Z6518,Z3534,Z3534⟩⟩,⟨⟨Z912,(R Z5138 u106 106),Z912,Z912⟩,⟨(R u36 Z1822 36),(R Z5502 u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2681,Z5986,Z2681,Z2681⟩,⟨Z3803,Z6698,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z270,(R Z4667 u124 124),Z7804,Z270⟩,⟨Z1114,(R Z5266 u124 124),Z1114,Z1114⟩,⟨(R (R Z2131 u106 106) u109 109),Z5632,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2941 57),Z6200,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4990 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1339 u94 94),(R Z5351 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2407,(R (R Z5765 u106 106) u109 109),Z2407,Z2407⟩,⟨Z3352,Z6386,Z3352,Z3352⟩⟩,⟨⟨Z758,(R Z5071 u124 124),Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5435 u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2612,Z5838,Z2612,Z2612⟩,⟨Z3594,Z6588,Z3594,Z3594⟩⟩,⟨⟨Z958,(R Z5164 u127 127),Z958,Z958⟩,⟨(R u36 Z1838 36),(R Z5520 u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2719,Z6022,Z2719,Z2719⟩,⟨Z3833,Z6861,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4115 u124 124),Z6897,(R u65 Z23 65)⟩,⟨(R u28 Z988 28),(R Z5189 u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u46 Z1926 46),Z5566,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z2815 126),Z6070,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4927 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1195,Z5292,Z1195,Z1195⟩,⟨Z2224,(R (R Z5652 u124 124) u127 127),Z2224,Z2224⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6252,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5021 u109 109),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1399 28),Z5385,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2463,(R (R Z5785 u106 106) u127 127),Z2463,Z2463⟩,⟨Z3427,Z6440,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),Z5095,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5470 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z5860 u124 124),Z2648,Z2648⟩,⟨Z3665,Z6632,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4253,Z7520,(R u65 Z62 65)⟩,⟨(R Z1021 u92 92),Z5209,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1981 7),Z5601,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u23 23),Z6112,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u65 Z421 65),Z4953,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1217 87),(R (R Z5312 u124 124) u127 127),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u36 Z2253 36),(R (R Z5731 u109 109) u127 127),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u28 Z3091 28),Z6308,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5037,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5401 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),(R Z5806 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3505,Z6484,Z3505,Z3505⟩⟩,⟨⟨Z899,(R Z5114 u127 127),Z899,Z899⟩,⟨(R u36 Z1771 36),Z5488,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2667,Z5960,Z2667,Z2667⟩,⟨Z3763,Z6672,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4443,Z7771,(R Z162 u12 12)⟩,⟨Z1076,Z5238,Z1076,Z1076⟩,⟨(R u36 Z2049 36),Z5620,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2911,Z6166,Z2911,Z2911⟩⟩,⟨⟨Z472,Z4976,Z472,Z472⟩,⟨(R u121 Z1274 121),Z5336,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5753 u106 106) u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3320,Z6352,Z3320,Z3320⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5056 u124 124) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1578 u23 23),Z5418,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5826 u109 109) u124 124),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3548,Z6526,Z3548,Z3548⟩⟩,⟨⟨Z916,(R Z5146 u124 124),Z916,Z916⟩,⟨(R u36 Z1826 36),(R Z5506 u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2685 36),Z5998,(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3818,Z6710,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z293,Z4905,Z7813,Z293⟩,⟨(R Z1127 u94 94),(R Z5270 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z5636 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2949 121),Z6208,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5005,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1347 28),Z5368,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2413,(R Z5769 u106 106),Z2413,Z2413⟩,⟨Z3372,Z6398,Z3372,Z3372⟩⟩,⟨⟨(R Z780 u12 12),Z5075,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5439,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2623,(R Z5842 u127 127),Z2623,Z2623⟩,⟨Z3609,Z6598,Z3609,Z3609⟩⟩,⟨⟨Z971,(R Z5169 u109 109),Z971,Z971⟩,⟨Z1873,(R Z5540 u124 124),Z1873,Z1873⟩,⟨(R (R Z2741 u54 54) u61 61),Z6030,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3858,Z6874,Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42035 ok42035)
