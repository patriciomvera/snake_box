import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s22222 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144014370239397942) (lf 90117) (lf 90117)) (node (lf 92370051022980) (lf 909831586185822270) (lf 92370051022980) (lf 92370051022980)) (node (lf 1695823) (lf 972868785286086694) (lf 1695823) (lf 1695823)) (lf 7986798647)) (node (node (lf 42334217805837) (lf 819738701910687768) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292748) (lf 936823495592640520) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 118761551708308) (lf 3195163)) (node (node (lf 1220629) (lf 1144006672785391656) (lf 1220629) (lf 1220629)) (node (lf 8120623129) (lf 675621314274443284) (lf 8120623129) (lf 8120623129)) (lf 1585320401054597152) (lf 3408215)) (node (node (lf 85232590957989897477251082) (lf 15704342630) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5302181955) (lf 7969876227838769135638) (lf 5302181955) (lf 5302181955)) (lf 7315497005) (lf 9328492572))) (node (node (node (lf 1335443) (lf 1144034161448697946) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 5903624711100845686792) (lf 1384489) (lf 1384489)) (node (lf 16040714443) (lf 909823888060923952) (lf 16040714443) (lf 16040714443)) (lf 958573)) (node (node (lf 1302673) (lf 1026904284770107416) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 8781316788803793485836) (lf 16040468655) (lf 16040468655)) (lf 729173) (lf 3211559)) (node (node (lf 84022336846697872777953286) (lf 112162400469046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732696719070832476190) (lf 7305676346494193844244) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 6778560549) (lf 3506533)) (node (node (lf 4228128799) (lf 1053942375477198902) (lf 4228128799) (lf 4228128799)) (node (lf 663623) (lf 7453250302382673575962) (lf 663623) (lf 663623)) (lf 132507192090799) (lf 119856096297004))) (node (node (node (lf 13221568645) (lf 92369177608216) (lf 13221568645) (lf 13221568645)) (node (lf 3288670217) (lf 7305631303900850290696) (lf 3288670217) (lf 3288670217)) (node (lf 123709085556881) (lf 972886377472131142) (lf 123709085556881) (lf 123709085556881)) (lf 3227907)) (node (node (lf 2214731785) (lf 15704342556) (lf 2214731785) (lf 2214731785)) (node (lf 11879653521) (lf 6125039685380314759180) (lf 11879653521) (lf 11879653521)) (lf 136354476007636) (lf 3178809)) (node (node (lf 1677910025) (lf 17046683706) (lf 1677910025) (lf 1677910025)) (node (lf 5033730115) (lf 5903651740395191353366) (lf 5033730115) (lf 5033730115)) (lf 8121098343) (lf 3449251)) (node (node (lf 18143888220177) (lf 1026940568653824090) (lf 18143888220177) (lf 18143888220177)) (node (lf 50032947060803) (lf 7453340377673756033056) (lf 50032947060803) (lf 50032947060803)) (lf 13577312605488510795824) (lf 14630871130))) (node (node (node (lf 79790579942186610048679940) (lf 10201022488) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 6494019600652427411464) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14698586323) (lf 3293453)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (node (lf 7986405415) (lf 8781541968785162420236) (lf 7986405415) (lf 7986405415)) (lf 120410617757850) (lf 3547567)) (node (node (lf 119307817394325) (lf 125358956118106) (lf 119307817394325) (lf 119307817394325)) (node (lf 5704884293) (lf 6493992586751244533782) (lf 5704884293) (lf 5704884293)) (lf 109412288176133265261609034) (lf 83572212072472)) (node (node (lf 6644129827) (lf 666609718919331852) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 7453340379872779288612) (lf 44535388921925) (lf 44535388921925)) (lf 2023603) (lf 16643981323)))) (node (node (node (node (lf 286731) (lf 981896878281670732) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 5460866824533992112136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 7453376411968333201450) (lf 7449747535) (lf 7449747535)) (lf 17114783927)) (node (node (lf 79174300680324) (lf 9371765728147973521432) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719399) (lf 5903624713299868942348) (lf 3288719399) (lf 3288719399)) (lf 5973368855) (lf 3440925)) (node (node (lf 10182728842672787832836) (lf 15033172012) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 171531867324440) (lf 7453178241490100633620) (lf 171531867324440) (lf 171531867324440)) (lf 15101198496) (lf 3391835)) (node (node (lf 119857371897994) (lf 131957099724906) (lf 119857371897994) (lf 119857371897994)) (node (lf 5302181955) (lf 936831192174034966) (lf 5302181955) (lf 5302181955)) (lf 69826572574823) (lf 100064886702108))) (node (node (node (lf 1089541) (lf 1144037459983581280) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 7969660047360073564168) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 7453376422963449479230) (lf 62127843434573) (lf 62127843434573)) (lf 14093884496544902529118)) (node (node (lf 1433739) (lf 11274616860) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 6493929530858903093260) (lf 12819226791) (lf 12819226791)) (lf 8120967257) (lf 3326247)) (node (node (lf 100615985488019) (lf 125356540198966) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 7969786154746709934100) (lf 12819292319) (lf 12819292319)) (lf 15369781412) (lf 3457387)) (node (node (lf 6375596059) (lf 9150593979034708475980) (lf 6375596059) (lf 6375596059)) (node (lf 581641) (lf 7453376403172240179226) (lf 581641) (lf 581641)) (lf 140203773485231) (lf 139647305891884))) (node (node (node (lf 11074183301) (lf 9150341748868272947224) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 720650713478463496) (lf 97318121824421) (lf 97318121824421)) (lf 1008921229322190992) (lf 3318163)) (node (node (lf 5436088337) (lf 119853613269020) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 7969714092754625363980) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1117015867454554264) (lf 3359035)) (node (node (lf 1677893641) (lf 128656551526476) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 6493947550754970746902) (lf 13624713411) (lf 13624713411)) (lf 843817) (lf 3391869)) (node (node (lf 87046200935750735069642768) (lf 1080989262411513956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410416455883) (lf 7674755349754201849888) (lf 120410416455883) (lf 120410416455883)) (lf 132507124760752) (lf 15301959780))) (node (node (node (lf 756683911430455428) (lf 123155503644696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053937981793255562) (lf 7453340364479616499720) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 14698569875) (lf 3260687)) (node (node (lf 3422740499) (lf 819747498003709992) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841239) (lf 8781559983183671934988) (lf 105015642841239) (lf 105015642841239)) (lf 8523620447) (lf 3342667)) (node (node (lf 972865490711134356) (lf 136354072559706) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125907840311491) (lf 6494019608349008805910) (lf 125907840311491) (lf 125907840311491)) (lf 131407411765419) (lf 819738704393715736)) (node (node (lf 15235063971) (lf 765696606900404250) (lf 15235063971) (lf 15235063971)) (node (lf 12249124497688531386436) (lf 7010528451209908797478) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 135255098540210) (lf 918834388870463542)))) (node (node (node (node (lf 1138821) (lf 1026937272601968724) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 6272523563778688778248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 909820589526040618) (lf 6375989319) (lf 6375989319)) (lf 16712122584)) (node (node (lf 139275) (lf 8412634115505134338072) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 6493920523659648335884) (lf 4228243499) (lf 4228243499)) (lf 6376022087) (lf 3178785)) (node (node (lf 117108257235077) (lf 16643981356) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909018) (lf 7305631310497920057364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7181492323) (lf 3277151)) (node (node (lf 15944730714125) (lf 139654083887216) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263053914246) (lf 7305631313796454940698) (lf 113263053914246) (lf 113263053914246)) (lf 69826438324327) (lf 139647305891868))) (node (node (node (lf 4630585349) (lf 1144042957541720170) (lf 4630585349) (lf 4630585349)) (node (lf 2751782921) (lf 7231799291609604079624) (lf 2751782921) (lf 2751782921)) (node (lf 7583965261) (lf 8781560010671462629438) (lf 7583965261) (lf 7583965261)) (lf 17114775790)) (node (node (lf 1695903) (lf 1053934678895296540) (lf 1695903) (lf 1695903)) (node (lf 62125695688749) (lf 7674521151578461880332) (lf 62125695688749) (lf 62125695688749)) (lf 6510288981) (lf 3260715)) (node (node (lf 819742003801809030) (lf 136351656640566) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1144019320927797406) (lf 7453367392674450538516) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 7449927719) (lf 3309935)) (node (node (lf 10805829787) (lf 9150593983432754987092) (lf 10805829787) (lf 10805829787)) (node (lf 729157) (lf 909811793433018394) (lf 729157) (lf 729157)) (lf 1144045712696787118) (lf 1105978))) (node (node (node (lf 188423) (lf 918817891967926296) (lf 188423) (lf 188423)) (node (lf 792726454291169416) (lf 7453223270889304653832) (lf 792726454291169416) (lf 792726454291169416)) (lf 1080987069898653840) (lf 3211529)) (node (node (lf 11879456909) (lf 100066832859176) (lf 11879456909) (lf 11879456909)) (node (lf 100067571941522) (lf 7453232280287582666764) (lf 100067571941522) (lf 100067571941522)) (lf 12765696389844703002698) (lf 3506491)) (node (node (lf 5972893705) (lf 119860995244116) (lf 5972893705) (lf 5972893705)) (node (lf 14161600707) (lf 693636812295585814) (lf 14161600707) (lf 14161600707)) (lf 827433) (lf 3539325)) (node (node (lf 10805780625) (lf 1117024657037197414) (lf 10805780625) (lf 10805780625)) (node (lf 129207314784459) (lf 7969930276531855818784) (lf 129207314784459) (lf 129207314784459)) (lf 958547) (lf 15704342535))) (node (node (node (lf 221195) (lf 131951596797976) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 7969876220142187741192) (lf 26941055131661) (lf 26941055131661)) (lf 12544308436063486623812) (lf 3195157)) (node (node (lf 12013707411) (lf 9150503887250951602216) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 5682272796012252938260) (lf 135801968320663) (lf 135801968320663)) (lf 8523604047) (lf 3539277)) (node (node (lf 1269787) (lf 128657893703776) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 7969759134248457289750) (lf 125907840311429) (lf 125907840311429)) (lf 129207784521898) (lf 981868287690473483)) (node (node (lf 15235113123) (lf 909815093511405600) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 7453340380972290916390) (lf 114912724082885) (lf 114912724082885)) (lf 2023543) (lf 1008906381149601846)))) (node (node (node (node (lf 1204359) (lf 1053962168901124186) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 7453115184498247565320) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027448523) (lf 7453367408067613327408) (lf 14027448523) (lf 14027448523)) (lf 1040507)) (node (node (lf 385055) (lf 9371864807339775852568) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 7453151215494289850380) (lf 7449600047) (lf 7449600047)) (lf 12618104419557378146326) (lf 3293473)) (node (node (lf 954846693886673028) (lf 100062403674156) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 7305649324896429572116) (lf 69823216705591) (lf 69823216705591)) (lf 15369789603) (lf 3440993)) (node (node (lf 1279039888305586188) (lf 918834386387435574) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5436399685) (lf 6272640667264605274138) (lf 5436399685) (lf 5436399685)) (lf 110621361578709332299202606) (lf 360459))) (node (node (node (lf 2483200005) (lf 819738698689249304) (lf 2483200005) (lf 2483200005)) (node (lf 3288670245) (lf 7969669054559328321544) (lf 3288670245) (lf 3288670245)) (node (lf 123709085573325) (lf 7674755369545411149892) (lf 123709085573325) (lf 123709085573325)) (lf 140204243271870)) (node (node (lf 1140957193) (lf 14227767324) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795094032) (lf 7305604284502109274124) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 136904298930389) (lf 3211569)) (node (node (lf 13745439023113) (lf 15301640250) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450145) (lf 891794096388620308) (lf 1450145) (lf 1450145)) (lf 65427854647335) (lf 3359091)) (node (node (lf 12819095707) (lf 1144030862041202772) (lf 12819095707) (lf 12819095707)) (node (lf 5973352457) (lf 7453232291282698944544) (lf 5973352457) (lf 5973352457)) (lf 7584210993) (lf 14227767307))) (node (node (node (lf 1237127) (lf 83569729175576) (lf 1237127) (lf 1237127)) (node (lf 96768365985928) (lf 7010510420318724866056) (lf 96768365985928) (lf 96768365985928)) (lf 5704933443) (lf 3178765)) (node (node (lf 14026940553) (lf 123156577386536) (lf 14026940553) (lf 14026940553)) (node (lf 3691405335) (lf 7453277316283856453644) (lf 3691405335) (lf 3691405335)) (lf 14698561738) (lf 3244351)) (node (node (lf 88520954929289) (lf 131955623329876) (lf 88520954929289) (lf 88520954929289)) (node (lf 1613893) (lf 7674566193072293806102) (lf 1613893) (lf 1613893)) (lf 13282196226605658701864) (lf 3441023)) (node (node (lf 1335331) (lf 9372063014101892137072) (lf 1335331) (lf 1335331)) (node (lf 8634004080183119200394) (lf 747687704405524516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 679987) (lf 16107233392))) (node (node (node (lf 1269899) (lf 7822239225953552613400) (lf 1269899) (lf 1269899)) (node (lf 59926403964941) (lf 891787499318853640) (lf 59926403964941) (lf 59926403964941)) (lf 119311307530437) (lf 3227927)) (node (node (lf 14161207443) (lf 1026913080863129640) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 7305586274501646270484) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332689952801) (lf 3391829)) (node (node (lf 32437673615379) (lf 15301656676) (lf 32437673615379) (lf 32437673615379)) (node (lf 1026932878448541828) (lf 855766398881218582) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7584194661) (lf 1080947482513244184)) (node (node (lf 88255274378863047984037892) (lf 909820591069544490) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 936861435992506508) (lf 891803991993270310) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800679) (lf 1053942377691824182))))) (node (node (node (node (node (lf 155653) (lf 9060532282) (lf 155653) (lf 155653)) (node (lf 125355601207458) (lf 909831586588475454) (lf 125355601207458) (lf 125355601207458)) (node (lf 5436465227) (lf 7453277332776530870314) (lf 5436465227) (lf 5436465227)) (lf 974903)) (node (node (lf 80999653353768227677749252) (lf 8633895965198249279512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 972852292611670024) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 972894631594852500) (lf 3244315)) (node (node (lf 46731190509587) (lf 9150638995239772962856) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120508441) (lf 6125012668180596998164) (lf 8120508441) (lf 8120508441)) (lf 123709622460577) (lf 3424599)) (node (node (lf 85232590957989897410068490) (lf 16107044966) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6912794691) (lf 891795195900248086) (lf 6912794691) (lf 6912794691)) (lf 1957999) (lf 1105948))) (node (node (node (lf 1597587) (lf 123154362843232) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 7305577260705321746440) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 8781560002974881234992) (lf 16040714439) (lf 16040714439)) (lf 208915397509228)) (node (node (lf 1433745) (lf 1053925882802782232) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 5682272791614206427148) (lf 11745452199) (lf 11745452199)) (lf 8120901717) (lf 3227943)) (node (node (lf 87421443301523) (lf 116560447045686) (lf 87421443301523) (lf 87421443301523)) (node (lf 11732696719070564040734) (lf 7453250299084138692628) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 107598678076771388835266596) (lf 3342697)) (node (node (lf 6375612447) (lf 9150666024534118629430) (lf 6375612447) (lf 6375612447)) (node (lf 5436399625) (lf 765696605356900378) (lf 5436399625) (lf 5436399625)) (lf 140203907735759) (lf 9328967724))) (node (node (node (lf 10000375941) (lf 6715371531134182948888) (lf 10000375941) (lf 10000375941)) (node (lf 401449) (lf 7453205256490795139080) (lf 401449) (lf 401449)) (node (lf 132505178579089) (lf 1071965570348073030) (lf 132505178579089) (lf 132505178579089)) (lf 3252619)) (node (node (lf 3288473609) (lf 16643981340) (lf 3288473609) (lf 3288473609)) (node (lf 16174686377) (lf 7231844329804901122060) (lf 16174686377) (lf 16174686377)) (lf 123159866671256) (lf 3211577)) (node (node (lf 5972893719) (lf 116561923440716) (lf 5972893719) (lf 5972893719)) (node (lf 5033746499) (lf 6051225692985136201750) (lf 5033746499) (lf 5033746499)) (lf 925799) (lf 3187075)) (node (node (lf 53328528777241) (lf 1144034160576086106) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 7453367399271520305184) (lf 58829979623499) (lf 58829979623499)) (lf 132507191877809) (lf 15033491552))) (node (node (node (lf 92919001391241) (lf 112160387203096) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532267570048622602) (lf 7453250292487068925960) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14295916739) (lf 3162383)) (node (node (lf 1543675923) (lf 136350717116456) (lf 1543675923) (lf 1543675923)) (node (lf 7986405399) (lf 7674755338759085572108) (lf 7986405399) (lf 7986405399)) (lf 6510338139) (lf 3457347)) (node (node (lf 119307280490633) (lf 14630568026) (lf 119307280490633) (lf 119307280490633)) (node (lf 6778626117) (lf 7453223278585886048278) (lf 6778626117) (lf 6778626117)) (lf 109412288176133265261609002) (lf 83572212203544)) (node (node (lf 11208532131) (lf 909804098395127820) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7453367401470543560740) (lf 44535388921869) (lf 44535388921869)) (lf 1859795) (lf 16644137080)))) (node (node (node (node (lf 286739) (lf 1026932874555457612) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 5682227753418909384712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 8781541985277836836906) (lf 5302214727) (lf 5302214727)) (lf 139654621749430)) (node (node (lf 918813498284261508) (lf 83569729290264) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259887) (lf 6051198665889813790732) (lf 4228259887) (lf 4228259887)) (lf 6376071239) (lf 3473693)) (node (node (lf 83418980732527781374738436) (lf 15301640236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 7969687075554907602964) (lf 34638576050203) (lf 34638576050203)) (lf 1859683) (lf 3440987)) (node (node (lf 981871590588432522) (lf 136355146301546) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630151012419) (lf 972859989193064470) (lf 56630151012419) (lf 56630151012419)) (lf 62129856897103) (lf 116557561364508))) (node (node (node (lf 872488965) (lf 1053967666459263076) (lf 872488965) (lf 872488965)) (node (lf 3288670247) (lf 5682272789415183171592) (lf 3288670247) (lf 3288670247)) (node (lf 7583965263) (lf 7674755366246876266558) (lf 7583965263) (lf 7583965263)) (lf 14093884496544902529086)) (node (node (lf 1695883) (lf 819747494782369820) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 7231799293808627335180) (lf 16040452263) (lf 16040452263)) (lf 6510288921) (lf 3162411)) (node (node (lf 6715326495144419672198) (lf 12214648886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325175) (lf 7305766418486741418004) (lf 17114325175) (lf 17114325175)) (lf 125909249589412) (lf 3162479)) (node (node (lf 4228112407) (lf 9150666036628746534988) (lf 4228112407) (lf 4228112407)) (node (lf 5973352517) (lf 891797394923503642) (lf 5973352517) (lf 5973352517)) (lf 1080995317913600174) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 9371702677753190219800) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 6125057697579801018376) (lf 92919941079177) (lf 92919941079177)) (lf 1080978823360118928) (lf 3350935)) (node (node (lf 5436219409) (lf 1117021358502264860) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 7453223273088327909388) (lf 3959873587) (lf 3959873587)) (lf 1794139) (lf 3391803)) (node (node (lf 5972893717) (lf 131955086458956) (lf 5972893717) (lf 5972893717)) (node (lf 14161584323) (lf 7231817313704694988822) (lf 14161584323) (lf 14161584323)) (lf 8121098341) (lf 3416479)) (node (node (lf 10625756950164884619280) (lf 1117018059967348836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129206509478091) (lf 7969903254934091546656) (lf 129206509478091) (lf 129206509478091)) (lf 132507124760752) (lf 1106022))) (node (node (node (lf 756688309476966532) (lf 125354526933016) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128654538793098) (lf 7305793433487435923464) (lf 128654538793098) (lf 128654538793098)) (lf 981901281160872082) (lf 3293455)) (node (node (lf 5570256915) (lf 92365822312488) (lf 5570256915) (lf 5570256915)) (node (lf 105015642742935) (lf 7969930265536739541004) (lf 105015642742935) (lf 105015642742935)) (lf 6376087631) (lf 3391821)) (node (node (lf 972861642219094152) (lf 139652607492186) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377182403) (lf 7010528442413815775254) (lf 125908377182403) (lf 125908377182403)) (lf 130857656139978) (lf 83571943882776)) (node (node (lf 11476983971) (lf 909811794976522266) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386380) (lf 7453250308979743342630) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 991349) (lf 954863185621057590)))) (node (node (node (node (lf 1204357) (lf 1053958870366240852) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 6493884492663606050824) (lf 96218610196643) (lf 96218610196643)) (node (lf 7449731143) (lf 8781559999676346351658) (lf 7449731143) (lf 7449731143)) (lf 2040054)) (node (node (lf 253969) (lf 918817893713018904) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 7010429357724455305228) (lf 7449468971) (lf 7449468971)) (lf 6375923735) (lf 3211553)) (node (node (lf 83572884127876) (lf 17046683692) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 7453205263087864905748) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6913024067) (lf 3318163)) (node (node (lf 18143888187405) (lf 139654620758136) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356253318) (lf 7453205266386399789082) (lf 13356253318) (lf 13356253318)) (lf 69826438324303) (lf 11275395112))) (node (node (node (lf 1409392645) (lf 1144046255204073483) (lf 1409392645) (lf 1409392645)) (node (lf 335911) (lf 7305586267904576503816) (lf 335911) (lf 335911)) (node (lf 62128917192781) (lf 972881979425620030) (lf 62128917192781) (lf 62128917192781)) (lf 140204243271870)) (node (node (lf 1695919) (lf 1116985074618007580) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 5903651734897633214476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 66526963769429) (lf 3309867)) (node (node (lf 819742003734659206) (lf 139650191573046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564849) (lf 7453376399873705295892) (lf 1564849) (lf 1564849)) (lf 6912794663) (lf 3342703)) (node (node (lf 10805829783) (lf 1026937270118940756) (lf 10805829783) (lf 10805829783)) (node (lf 5973254153) (lf 936833391197290522) (lf 5973254153) (lf 5973254153)) (lf 1974385) (lf 475147))) (node (node (node (lf 319495) (lf 954846689523761176) (lf 319495) (lf 319495)) (node (lf 96768366002340) (lf 738665111987978248) (lf 96768366002340) (lf 96768366002340)) (lf 1728595) (lf 3227913)) (node (node (lf 14026940557) (lf 11274764328) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 8781397853597086302220) (lf 1499191) (lf 1499191)) (lf 12765696389844703002650) (lf 3522875)) (node (node (lf 88520954929301) (lf 125358553464916) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235342531) (lf 6272613643467817746454) (lf 15235342531) (lf 15235342531)) (lf 991345) (lf 3359103)) (node (node (lf 15100813465) (lf 1144050653250650214) (lf 15100813465) (lf 15100813465)) (node (lf 129207314800843) (lf 972865486751203360) (lf 129207314800843) (lf 129207314800843)) (lf 1007715) (lf 15704580202))) (node (node (node (lf 352267) (lf 136349643374616) (lf 352267) (lf 352267)) (node (lf 59926672416811) (lf 7453376393276635529224) (lf 59926672416811) (lf 59926672416811)) (lf 12544308436063486623764) (lf 3227925)) (node (node (lf 14161191059) (lf 981877084589342760) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 5903633724897170210836) (lf 855784546461073558) (lf 855784546461073558)) (lf 105785658228184424664121374) (lf 3408207)) (node (node (lf 32437673631771) (lf 131956428636256) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377182341) (lf 7453277321781414592534) (lf 125908377182341) (lf 125908377182341)) (lf 7584194667) (lf 981868290979348504)) (node (node (lf 1351717) (lf 909815093914058784) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 855775194974240806) (lf 112713566560397) (lf 112713566560397)) (lf 8523817079) (lf 1008906381418037302)))) (node (node (node (node (lf 1204363) (lf 1080983766665396314) (lf 1204363) (lf 1204363)) (node (lf 819747502366670982) (lf 7674476113383164837896) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14027448519) (lf 7453376415266868084784) (lf 14027448519) (lf 14027448519)) (lf 1007723)) (node (node (lf 81605370723245044590002182) (lf 9150539907251877609496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 7674512144379207122956) (lf 11879702699) (lf 11879702699)) (lf 12618104422856315682838) (lf 3195173)) (node (node (lf 116558232961156) (lf 1117004865827602476) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705583) (lf 7453223277486374420500) (lf 69823216705583) (lf 69823216705583)) (lf 15772442819) (lf 3490145)) (node (node (lf 1302559) (lf 8855355989767643299894) (lf 1302559) (lf 1302559)) (node (lf 581701) (lf 7453232287984164061210) (lf 581701) (lf 581701)) (lf 110621361574202983892762670) (lf 1138732))) (node (node (node (lf 9463472261) (lf 1026904284635299864) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 675614717204676616) (lf 2751766537) (lf 2751766537)) (node (lf 132505178595533) (lf 7969930296323065118788) (lf 132505178595533) (lf 132505178595533)) (lf 3162371)) (node (node (lf 2214731789) (lf 14630469660) (lf 2214731789) (lf 2214731789)) (node (lf 11879702697) (lf 7453178237092054122508) (lf 11879702697) (lf 11879702697)) (lf 123709622493337) (lf 3244337)) (node (node (lf 1677910037) (lf 835642) (lf 1677910037) (lf 1677910037)) (node (lf 12752126112) (lf 7674755343157132083220) (lf 12752126112) (lf 12752126112)) (lf 7584145509) (lf 3473779)) (node (node (lf 12819095703) (lf 8855491114249139077204) (lf 12819095703) (lf 12819095703)) (node (lf 663561) (lf 7453250305681208459296) (lf 663561) (lf 663561)) (lf 62129856716849) (lf 14228217940))) (node (node (node (lf 1368199) (lf 1116976278525018136) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 7453232278088559411208) (lf 1400875) (lf 1400875)) (lf 5704933395) (lf 3195149)) (node (node (lf 11879587985) (lf 125355600674856) (lf 11879587985) (lf 11879587985)) (node (lf 4228309031) (lf 7453340366678639755276) (lf 4228309031) (lf 4228309031)) (lf 14698561690) (lf 3277119)) (node (node (lf 119307817394327) (lf 136353669906516) (lf 119307817394327) (lf 119307817394327)) (node (lf 6778560579) (lf 7969714098252183502870) (lf 6778560579) (lf 6778560579)) (lf 1925227) (lf 3506559)) (node (node (lf 2617548835) (lf 909801899371872264) (lf 2617548835) (lf 2617548835)) (node (lf 8634058123378647646346) (lf 7453250307880231714852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 111830139851395718072385586) (lf 16107044875))) (node (node (node (lf 1400971) (lf 8043600154838469885976) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 7674755336560062316552) (lf 26941055082509) (lf 26941055082509)) (lf 117112149942421) (lf 3277079)) (node (node (lf 12013756563) (lf 9150611973642008690728) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 7453160227091591118868) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1585320401457315920) (lf 3424597)) (node (node (lf 50031738740763) (lf 131956697071716) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276495052932) (lf 8781505945485701529622) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584194637) (lf 1116976279532273688)) (node (node (lf 10773348921001831055364) (lf 909820591472197674) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114362968260748) (lf 7674755353052736733222) (lf 114362968260748) (lf 114362968260748)) (lf 1040503) (lf 1080963973643681803))))) (node (node (node (node (node (lf 286725) (lf 131948912001035) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 114357061795920) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 7453340383171314171946) (lf 5436465223) (lf 5436465223)) (lf 17114800375)) (node (node (lf 81000833945388945089052676) (lf 8855256894083166552088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 5534689831825006821388) (lf 1433647) (lf 1433647)) (lf 117112082825364) (lf 3277083)) (node (node (lf 46731190542357) (lf 12214255660) (lf 46731190542357) (lf 46731190542357)) (node (lf 171527438139416) (lf 7231817312605183361044) (lf 171527438139416) (lf 171527438139416)) (lf 15101264080) (lf 3490135)) (node (node (lf 120407194820755) (lf 16643981414) (lf 120407194820755) (lf 120407194820755)) (node (lf 6912860231) (lf 7674755344256643710998) (lf 6912860231) (lf 6912860231)) (lf 62129856929895) (lf 229387))) (node (node (node (lf 1597603) (lf 1080987063388209163) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 7453151213295266594824) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 972874282844225584) (lf 1712209) (lf 1712209)) (lf 2089087)) (node (node (lf 1695889) (lf 1143997876692369432) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 6051207673089068548108) (lf 12819226795) (lf 12819226795)) (lf 5973385241) (lf 3260711)) (node (node (lf 100615582834835) (lf 119858981978166) (lf 100615582834835) (lf 100615582834835)) (node (lf 96114251522628260181950494) (lf 7305703368091958116372) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 125909316706469) (lf 3359083)) (node (node (lf 2080595991) (lf 1117024657037197370) (lf 2080595991) (lf 2080595991)) (node (lf 729159) (lf 7453277323980437848090) (lf 729159) (lf 729159)) (lf 140203907735727) (lf 128652189450284))) (node (node (node (lf 11074117765) (lf 8264898033328603856920) (lf 11074117765) (lf 11074117765)) (node (lf 3288670217) (lf 7674566185375712411656) (lf 3288670217) (lf 3288670217)) (node (lf 132506252353681) (lf 7969930299621600002122) (lf 132506252353681) (lf 132506252353681)) (lf 3260675)) (node (node (lf 5435957257) (lf 17046683676) (lf 5435957257) (lf 5435957257)) (node (lf 132503030800529) (lf 7305631306099873546252) (lf 132503030800529) (lf 132503030800529)) (lf 136354006204568) (lf 3227961)) (node (node (lf 18143619751945) (lf 125358016593996) (lf 18143619751945) (lf 18143619751945)) (node (lf 97322144410151951708749891) (lf 6125012669280108625942) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 991335) (lf 3219847)) (node (node (lf 53328528777233) (lf 9150666047623862812768) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385855918090) (lf 7453376406470775062560) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16175186128) (lf 15033524320))) (node (node (node (lf 6198790635083801870468) (lf 116558433779736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90068884532267569981440010) (lf 7453277314084833198088) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14295916691) (lf 3211535)) (node (node (lf 1812111379) (lf 139649252048936) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 7969903243938975268876) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034767) (lf 3195211)) (node (node (lf 119307817394313) (lf 128657491050586) (lf 119307817394313) (lf 119307817394313)) (node (lf 6778691653) (lf 7453232285785140805654) (lf 6778691653) (lf 6778691653)) (lf 131407411962059) (lf 10201653272)) (node (node (lf 11476967587) (lf 909804098797781004) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 7453376408669798318116) (lf 42336231399437) (lf 42336231399437)) (lf 1859763) (lf 17046757502)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053954472319729740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 5903588682303826657288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989323) (lf 7674755355251759988778) (lf 6375989323) (lf 6375989323)) (lf 2039929)) (node (node (lf 112159850864778) (lf 7822338305145354944536) (lf 112159850864778) (lf 112159850864778)) (node (lf 7449485359) (lf 6124985642184786214924) (lf 7449485359) (lf 7449485359)) (lf 6376071191) (lf 3490077)) (node (node (lf 10182981044251920580612) (lf 835628) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 6125039689778361270292) (lf 32439015923739) (lf 32439015923739)) (lf 6913040483) (lf 3473755)) (node (node (lf 18143888236565) (lf 139653681234026) (lf 18143888236565) (lf 18143888236565)) (node (lf 6912860231) (lf 6125039693076896153626) (lf 6912860231) (lf 6912860231)) (lf 69826572574799) (lf 125353654517788))) (node (node (node (lf 1409359877) (lf 139647037456486) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 5903633718300100444168) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 7969903271426765963326) (lf 62128917192783) (lf 62128917192783)) (lf 14093884496544902398014)) (node (node (lf 1302663) (lf 92362869375004) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 7305586270103599759372) (lf 16040583343) (lf 16040583343)) (lf 991321) (lf 3195179)) (node (node (lf 711652314142883974) (lf 128655075131446) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325167) (lf 7453340371076686266388) (lf 17114325167) (lf 17114325167)) (lf 15369535652) (lf 3260783)) (node (node (lf 6375596055) (lf 8265123246295321624660) (lf 6375596055) (lf 6375596055)) (node (lf 663621) (lf 7674755346455666966554) (lf 663621) (lf 663621)) (lf 9372026984762365821102) (lf 12214255627))) (node (node (node (lf 13221798021) (lf 10200907800) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 6272631650169745866760) (lf 97318121824393) (lf 97318121824393)) (lf 8855446076609906966672) (lf 3482023)) (node (node (lf 9731940489) (lf 92365822197800) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 6272640659568023879692) (lf 12282388643) (lf 12282388643)) (lf 52232909840411) (lf 3440955)) (node (node (lf 2214797321) (lf 136353133035596) (lf 2214797321) (lf 2214797321)) (node (lf 15235326147) (lf 7453178242589612261398) (lf 15235326147) (lf 15235326147)) (lf 925797) (lf 3473789)) (node (node (lf 10805829785) (lf 9150666049822886068324) (lf 10805829785) (lf 10805829785)) (node (lf 120410282221763) (lf 909815091967901728) (lf 120410282221763) (lf 120410282221763)) (lf 16174940336) (lf 835595))) (node (node (node (lf 756688309946753158) (lf 10201382936) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128654337392778) (lf 7453367386077380771848) (lf 128654337392778) (lf 128654337392778)) (lf 1744981) (lf 3326223)) (node (node (lf 10134659219) (lf 1116985074618155048) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 936825694615896076) (lf 135802505322663) (lf 135802505322663)) (lf 8523604059) (lf 3457357)) (node (node (lf 972865490711134344) (lf 125359358771296) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 125908377247941) (lf 7305676347593705472022) (lf 125908377247941) (lf 125908377247941)) (lf 130857656139946) (lf 918817896196046872)) (node (node (lf 12013854883) (lf 909811795379175450) (lf 12013854883) (lf 12013854883)) (node (lf 12249124496039062568972) (lf 7453277330577507614758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 958565) (lf 954863185889493046)))) (node (node (node (node (lf 1335429) (lf 1008926172627337306) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 7231754255613330292744) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449862223) (lf 972870984309342250) (lf 7449862223) (lf 7449862223)) (lf 16712122584)) (node (node (lf 385041) (lf 8633995044390051610648) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 7231790286609372577804) (lf 4228243495) (lf 4228243495)) (lf 12618104422856315781190) (lf 3244321)) (node (node (lf 954846693886673028) (lf 918834384642424876) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124557991190806554) (lf 7674566191972782178324) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15772459235) (lf 3375457)) (node (node (lf 1279039888305635340) (lf 1053942375476838454) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13826056326) (lf 7969714100451206758426) (lf 13826056326) (lf 13826056326)) (lf 69826438291535) (lf 11274616843))) (node (node (node (lf 2483134469) (lf 1144050653854679160) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 7453160220494521352200) (lf 2751782921) (lf 2751782921)) (node (lf 7584096337) (lf 7674737355146901635140) (lf 7584096337) (lf 7584096337)) (lf 17114775742)) (node (node (lf 7600842271574581133446) (lf 12214255644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126824) (lf 6125012663782550487052) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8120967257) (lf 3457325)) (node (node (lf 1253401) (lf 14227767354) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 7674737328758622568468) (lf 1564833) (lf 1564833)) (lf 56631493189671) (lf 3457393)) (node (node (lf 12819112095) (lf 1053958868151615572) (lf 12819112095) (lf 12819112095)) (node (lf 565257) (lf 972862188216320026) (lf 565257) (lf 565257)) (lf 7584211053) (lf 1138746))) (node (node (node (lf 581639) (lf 981868287690637336) (lf 581639) (lf 581639)) (node (lf 92919873962120) (lf 6272640657369000624136) (lf 92919873962120) (lf 92919873962120)) (lf 696403) (lf 3260681)) (node (node (lf 10805715081) (lf 116559507521576) (lf 10805715081) (lf 10805715081)) (node (lf 4228309043) (lf 7305676342096147333132) (lf 4228309043) (lf 4228309043)) (lf 12765696388194831515674) (lf 3162431)) (node (node (lf 84122774184073) (lf 14227914836) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 7305631311597431685142) (lf 15235375299) (lf 15235375299)) (lf 925737) (lf 3383707)) (node (node (lf 15100813457) (lf 9150666053121420951658) (lf 15100813457) (lf 15100813457)) (node (lf 129207314768067) (lf 6494001601647080685604) (lf 129207314768067) (lf 129207314768067)) (lf 1007699) (lf 15704342539))) (node (node (node (lf 614411) (lf 139648178307096) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 7674737322161552801800) (lf 24741897609229) (lf 24741897609229)) (lf 12544308434414017740820) (lf 3162391)) (node (node (lf 10403111059) (lf 9150566937645734903848) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 6272568606372032331796) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1843297) (lf 3342673)) (node (node (lf 32437539397651) (lf 136354475212896) (lf 32437539397651) (lf 32437539397651)) (node (lf 1026937276964839618) (lf 7305766419586253045782) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7315742797) (lf 1008889888475185176)) (node (node (lf 55528357404707) (lf 909818392046288934) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912724033677) (lf 8781505954281794551846) (lf 114912724033677) (lf 114912724033677)) (lf 991351) (lf 1026920779927552054)))) (node (node (node (node (lf 1335435) (lf 1144034160575987719) (lf 1335435) (lf 1335435)) (node (lf 819750800968704134) (lf 5534689829625983565832) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16040730831) (lf 7674755358550294872112) (lf 16040730831) (lf 16040730831)) (lf 1007707)) (node (node (lf 1187979) (lf 981868288496320536) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 7969660049559096819724) (lf 11879702695) (lf 11879702695)) (lf 1777753) (lf 3227941)) (node (node (lf 116558434312324) (lf 1117021358502264876) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216705567) (lf 7969732111551181389844) (lf 69823216705567) (lf 69823216705567)) (lf 15772442787) (lf 3514795)) (node (node (lf 2214846491) (lf 981884781170737206) (lf 2214846491) (lf 2214846491)) (node (lf 4765294601) (lf 747682206847385626) (lf 4765294601) (lf 4765294601)) (lf 140203907735787) (lf 100064886702124))) (node (node (node (lf 10000343173) (lf 83569729044504) (lf 10000343173) (lf 10000343173)) (node (lf 335909) (lf 5903651732698609958920) (lf 335909) (lf 335909)) (node (lf 132506252353743) (lf 7674755370644922777670) (lf 132506252353743) (lf 132506252353743)) (lf 3187075)) (node (node (lf 3288473613) (lf 15301640220) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849705) (lf 7969687071156861091852) (lf 132503030849705) (lf 132503030849705)) (lf 136903762026649) (lf 3260721)) (node (node (lf 18143619768329) (lf 15704342586) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 7969930269934786052116) (lf 1597507) (lf 1597507)) (lf 8121016421) (lf 3506547)) (node (node (lf 855771900802187414) (lf 9371999948313946046548) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 729097) (lf 7453277327278972731424) (lf 729097) (lf 729097)) (lf 7584194641) (lf 14630838362))) (node (node (node (lf 1630343) (lf 1143997876691894296) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 747672311242735624) (lf 58827831877675) (lf 58827831877675)) (lf 745555) (lf 3244301)) (node (node (lf 14027071633) (lf 11275124776) (lf 14027071633) (lf 14027071633)) (node (lf 4228309015) (lf 7453367388276404027404) (lf 4228309015) (lf 4228309015)) (lf 14698496154) (lf 3309887)) (node (node (lf 119307280507017) (lf 139652204838996) (lf 119307280507017) (lf 119307280507017)) (node (lf 46734412128323) (lf 720658410059857942) (lf 46734412128323) (lf 46734412128323)) (lf 59930564976683) (lf 3539327)) (node (node (lf 2885984291) (lf 909801899774525448) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 7453277329477995986980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023651) (lf 16643981319))) (node (node (node (lf 1663115) (lf 8264961083723387158552) (lf 1663115) (lf 1663115)) (node (lf 59926672416781) (lf 909801897828368392) (lf 59926672416781) (lf 59926672416781)) (lf 119311307415701) (lf 3293463)) (node (node (lf 14161240211) (lf 1053934678895804456) (lf 14161240211) (lf 14161240211)) (node (lf 3691323417) (lf 7674521155976508391444) (lf 3691323417) (lf 3691323417)) (lf 1585320401457315872) (lf 3490133)) (node (node (lf 85231410240267290920763402) (lf 136354743648356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172895966150788) (lf 7453367393773962166294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584194605) (lf 1143997877296545816)) (node (node (lf 125905424130211) (lf 909823889604427824) (lf 125905424130211) (lf 125905424130211)) (node (lf 112713499443340) (lf 7969903258232626429990) (lf 112713499443340) (lf 112713499443340)) (lf 8523800631) (lf 1116992772206690358))))) (node (node (node (node (node (lf 155659) (lf 954875280517398604) (lf 155659) (lf 155659)) (node (lf 125355601207428) (lf 130849736343646) (lf 125355601207428) (lf 125355601207428)) (node (lf 6376005711) (lf 7453367404769078444074) (lf 6376005711) (lf 6376005711)) (lf 16712130743)) (node (node (lf 81000834017446539126980612) (lf 9150404799263056248856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 5682263784414951669772) (lf 3288719403) (lf 3288719403)) (lf 118761551593620) (lf 3293467)) (node (node (lf 46731190509573) (lf 14227767340) (lf 46731190509573) (lf 46731190509573)) (node (lf 1405189058061467672) (lf 7305604288900155785236) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 15101264032) (lf 3359067)) (node (node (lf 86871821664394) (lf 17046683750) (lf 86871821664394) (lf 86871821664394)) (node (lf 843847) (lf 7969930271034297679894) (lf 843847) (lf 843847)) (lf 69826572574827) (lf 1138716))) (node (node (node (lf 7158066364012550996100) (lf 1144037459715145824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 7674512142180183867400) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412365) (lf 7453367415764194721854) (lf 53331750412365) (lf 53331750412365)) (lf 69826438225983)) (node (node (lf 1302667) (lf 9372062965723380514840) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 6272568601973985820684) (lf 16040452267) (lf 16040452267)) (lf 794713) (lf 3309863)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292335) (lf 7453277320681902964756) (lf 12819292335) (lf 12819292335)) (lf 15369781444) (lf 3391851)) (node (node (lf 4228112411) (lf 1144050653250650170) (lf 4228112411) (lf 4228112411)) (node (lf 5973270537) (lf 7453340374375221149722) (lf 5973270537) (lf 5973270537)) (lf 140203773485263) (lf 131950724382764))) (node (node (node (lf 13221601413) (lf 756688307127386136) (lf 13221601413) (lf 13221601413)) (node (lf 335881) (lf 7969714090555602108424) (lf 335881) (lf 335881)) (node (lf 1080987069898670284) (lf 936859779476357194) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3293443)) (node (node (lf 3288604689) (lf 100062403674140) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 7453205258689818394636) (lf 16174686353) (lf 16174686353)) (lf 136354476007576) (lf 3277113)) (node (node (lf 2214797333) (lf 13691043916) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 6272586621870053474326) (lf 13356277955) (lf 13356277955)) (lf 8121016361) (lf 3375485)) (node (node (lf 10625473221738958618640) (lf 1053967664244637796) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291233317385788735498) (lf 7674737335355692335136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175186096) (lf 15301640203))) (node (node (node (lf 684626317392527492) (lf 119856968712216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95668988559498) (lf 792708307516522504) (lf 95668988559498) (lf 95668988559498)) (lf 14698569923) (lf 3244303)) (node (node (lf 1812127763) (lf 819747495050919976) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 909804096851623948) (lf 105015642841255) (lf 105015642841255)) (lf 69825498701915) (lf 3260747)) (node (node (lf 720660063086346376) (lf 131956025983066) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289283) (lf 747680007824130070) (lf 117111747289283) (lf 117111747289283)) (lf 131407411962027) (lf 819738704125280280)) (node (node (lf 12013838499) (lf 936825696159399948) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 7674755351953225105444) (lf 44535388872717) (lf 44535388872717)) (lf 1728691) (lf 17046683659)))) (node (node (node (node (lf 1106053) (lf 981901276328181844) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 6051162634893771505672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 7969903260431649685546) (lf 7449731147) (lf 7449731147)) (lf 991321)) (node (node (lf 112159649513604) (lf 8043699234030272217112) (lf 112159649513604) (lf 112159649513604)) (node (lf 3154468903) (lf 6272559594774731063308) (lf 3154468903) (lf 3154468903)) (lf 5973270551) (lf 3522845)) (node (node (lf 117108257235091) (lf 15704342572) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909034) (lf 7231844334202947633172) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7181475939) (lf 3490139)) (node (node (lf 18143888236557) (lf 136355548954736) (lf 18143888236557) (lf 18143888236557)) (node (lf 113263053914246) (lf 7231844337501482516506) (lf 113263053914246) (lf 113263053914246)) (lf 69826572574767) (lf 128652189450268))) (node (node (node (lf 2483101701) (lf 1080992562758418538) (lf 2483101701) (lf 2483101701)) (node (lf 3288670247) (lf 6272568599774962565128) (lf 3288670247) (lf 3288670247)) (node (lf 6510223437) (lf 909831584642318398) (lf 6510223437) (lf 6510223437)) (lf 140204310388927)) (node (node (lf 1433759) (lf 92365822165020) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 7453160222693544607756) (lf 1450033) (lf 1450033)) (lf 729113) (lf 3244331)) (node (node (lf 819738705199775878) (lf 131953610063926) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 17114325151) (lf 7305793440084505690132) (lf 17114325151) (lf 17114325151)) (lf 7449927751) (lf 3285391)) (node (node (lf 6375858207) (lf 981901273845153876) (lf 6375858207) (lf 6375858207)) (node (lf 5436383241) (lf 7969903251635556663322) (lf 5436383241) (lf 5436383241)) (lf 1144046262788145326) (lf 12214951990))) (node (node (node (lf 73735) (lf 819738698689380376) (lf 73735) (lf 73735)) (node (lf 97318121808009) (lf 6493992579054663139336) (lf 97318121808009) (lf 97318121808009)) (lf 1080987069898670224) (lf 3178761)) (node (node (lf 10805715085) (lf 1116985074618040360) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 7305658327697637818380) (lf 12282388627) (lf 12282388627)) (lf 50033349713947) (lf 3473723)) (node (node (lf 5972959257) (lf 139651667968076) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 7674539171474529533974) (lf 13624729795) (lf 13624729795)) (lf 991333) (lf 3506557)) (node (node (lf 15100813471) (lf 1117021358502264934) (lf 15100813471) (lf 15100813471)) (node (lf 129206375243971) (lf 8781559994178788212768) (lf 129206375243971) (lf 129206375243971)) (lf 974965) (lf 1138790))) (node (node (node (lf 106507) (lf 128653061865496) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 7674728314962298044424) (lf 26941055131685) (lf 26941055131685)) (lf 46734814781461) (lf 3178773)) (node (node (lf 10403094675) (lf 918826689806041128) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 972854491634925580) (lf 135802505322647) (lf 135802505322647)) (lf 69825364451407) (lf 3490125)) (node (node (lf 972865490711117960) (lf 15033221216) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 117111747289221) (lf 7453250300183650320406) (lf 117111747289221) (lf 117111747289221)) (lf 130857655943338) (lf 954846689523597323)) (node (node (lf 15235080355) (lf 84670247845914) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531337228) (lf 792724800190939174) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 958549) (lf 981884783653765174)))) (node (node (node (node (lf 1597573) (lf 1026940571136852058) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 7305541231908302716936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465414) (lf 7453340386469849055280) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2040024)) (node (node (lf 647185) (lf 9150503878454858579992) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 7305577262904345001996) (lf 7449468967) (lf 7449468967)) (lf 12618104422856315781142) (lf 3277089)) (node (node (lf 116558434312338) (lf 954863182198259756) (lf 116558434312338) (lf 116558434312338)) (node (lf 1564735) (lf 7969714097152671875092) (lf 1564735) (lf 1564735)) (lf 15369789635) (lf 3408225)) (node (node (lf 1279038238836817932) (lf 8412634131997808754742) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 113263053914246) (lf 7453223280784909303834) (lf 113263053914246) (lf 113263053914246)) (lf 110620845065368920025317422) (lf 1080956277062172683))) (node (node (node (lf 4630618117) (lf 10200776728) (lf 4630618117) (lf 4630618117)) (node (lf 3288670245) (lf 7674521149379438624776) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298487312) (lf 7969885260326791331908) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17114710206)) (node (node (lf 1187857) (lf 475164) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 7231817308207136849932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6510288921) (lf 3178801)) (node (node (lf 18143619768341) (lf 15033172026) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243169) (lf 7969885233938512265236) (lf 12819243169) (lf 12819243169)) (lf 61029808136231) (lf 3482023)) (node (node (lf 10671579287) (lf 1080980466318491732) (lf 10671579287) (lf 10671579287)) (node (lf 729169) (lf 7453223284083444187168) (lf 729169) (lf 729169)) (lf 7584211025) (lf 14228185172))) (node (node (node (lf 1122439) (lf 1026904284635430936) (lf 1122439) (lf 1122439)) (node (lf 96768366002312) (lf 6494001586253917896712) (lf 96768366002312) (lf 96768366002312)) (lf 6107603027) (lf 3293449)) (node (node (lf 11879456905) (lf 119858042454056) (lf 11879456905) (lf 11879456905)) (node (lf 3691405351) (lf 7453250294686092181516) (lf 3691405351) (lf 3691405351)) (lf 120410684874907) (lf 3211583)) (node (node (lf 119307280507029) (lf 128657088397396) (lf 119307280507029) (lf 119307280507029)) (node (lf 8338874188302428700867) (lf 7453205264187376533526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 991273) (lf 3408255)) (node (node (lf 1008894837821472912) (lf 9372063010803357253738) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8043708269824413548682) (lf 7453232293481722200100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811091) (lf 15704612970))) (node (node (node (lf 1155211) (lf 7527091320773662916632) (lf 1155211) (lf 1155211)) (node (lf 59926403964965) (lf 7969885227341442498568) (lf 59926403964965) (lf 59926403964965)) (lf 12544308436063486509076) (lf 3211543)) (node (node (lf 12013723795) (lf 1008898682353614888) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 7231799298206673846292) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 53332690018337) (lf 3375445)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (node (lf 954875284410613892) (lf 7453340372176197894166) (lf 954875284410613892) (lf 954875284410613892)) (lf 7315742765) (lf 83571944243224)) (node (node (lf 10773096719422698307588) (lf 909818392448942118) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114362968260804) (lf 7453367402570055188518) (lf 114362968260804) (lf 114362968260804)) (lf 8121147447) (lf 100064618659894)))) (node (node (node (node (lf 1597579) (lf 1144034161180262490) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 5682263782215928414216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 7969903263730184568880) (lf 13893198023) (lf 13893198023)) (lf 1007675)) (node (node (lf 1187975) (lf 9150566928849641881624) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 666609716973174796) (lf 12819243183) (lf 12819243183)) (lf 6510288981) (lf 3162407)) (node (node (lf 3691192343) (lf 1117024657037197356) (lf 3691192343) (lf 3691192343)) (node (lf 11732412989545260630046) (lf 7453232284685629177876) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1876069) (lf 3457381)) (node (node (lf 2214846487) (lf 1026920777444524086) (lf 2214846487) (lf 2214846487)) (node (lf 5973352519) (lf 7010528444612839030810) (lf 5973352519) (lf 5973352519)) (lf 132507192090831) (lf 116557561364524))) (node (node (node (lf 11074084997) (lf 1116976278524887064) (lf 11074084997) (lf 11074084997)) (node (lf 2751766537) (lf 7453178234893030866952) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353741) (lf 7969930297422576746566) (lf 132506252353741) (lf 132506252353741)) (lf 3195139)) (node (node (lf 5435957261) (lf 835612) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 693631314737446924) (lf 16174686383) (lf 16174686383)) (lf 136904298930329) (lf 3309873)) (node (node (lf 2214797335) (lf 16643981370) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 972858889681436692) (lf 4765294659) (lf 4765294659)) (lf 843877) (lf 3252619)) (node (node (lf 1318945) (lf 9372026969911710318676) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 7305766425083811184672) (lf 1663051) (lf 1663051)) (lf 7583965233) (lf 14630469643))) (node (node (node (lf 2751668233) (lf 100065759117336) (lf 2751668233) (lf 2751668233)) (node (lf 90067113590792198824411146) (lf 8781397851398063046664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6107586627) (lf 3260685)) (node (node (lf 14027202705) (lf 128654135607336) (lf 14027202705) (lf 14027202705)) (node (lf 3691307031) (lf 7453376395475658784780) (lf 3691307031) (lf 3691307031)) (lf 120410617757850) (lf 3350935)) (node (node (lf 88520954912905) (lf 123159932829786) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042021443) (lf 6272631657866327261206) (lf 55531042021443) (lf 55531042021443)) (lf 61030076604459) (lf 83564762955787)) (node (node (lf 2886000675) (lf 666609718516678668) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 792723700679311396) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 16644104312))) (node (node (node (lf 1155085) (lf 8412535036313332006936) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292772) (lf 7969930263337716285448) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 118761551708356) (lf 3162395)) (node (node (lf 7748434236364146507923) (lf 1116985074618515496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120623145) (lf 7969669061156398088212) (lf 8120623145) (lf 8120623145)) (lf 1585320401457250336) (lf 3359063)) (node (node (lf 85232590831888008332066826) (lf 139653278580836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026937276964839556) (lf 7674728322658879438870) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7315693613) (lf 92368305192988)) (node (node (lf 125905424130181) (lf 909823890007081008) (lf 125905424130181) (lf 125905424130181)) (node (lf 114362968211596) (lf 909818390502785062) (lf 114362968211596) (lf 114362968211596)) (lf 974951) (lf 1116992772475125814))))))
set_option maxRecDepth 524288 in
private def p22222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4233ccd7f19962fb45f58a5b17362d946c0813889d701cc03b826503ba34045eb413981ce069c061804f061601cc145813903062ffc27684eb1a9e0c9209cc04f0d061cfc33c8d3d027a04e45dc8d579a3e2c7a665cd7f1b020a546ab8a3f174a2d34061822d035635446658b930272347c5844d57852a01c40d38d570616077c6c7c2650d5a1d1436b8d529aaf300c14a81a716de298c1168d569b1b1a141324d378b3a18da342cd370d09362e06e844a9aff35fc6c481a71b02362c5f68beb14b62d941458241018605046a98cf50dbb1c4c36e4d8b834e0a546c18d8b14ca2dcc56c81410172332a6c5c295034e1b645b78a631aaf030c6ab46d9852a014c0d38d530db232fa6c1c22b1b0536265f88c1714d22ddc14480c3045a05046c3c1a51b0b0b7c66546d98d461cfc36c4d83846229926c0c2db05ba2d926bfcb9b174e28fc5d28b4d052a08b417280c3028206ac66546e98dbe1ba2644c03f1911019601e80649afb1d0c33f413781c604dc0904d7b8046004c1bd406980ae01a26bcc0ef004d31be01f8c6e9aef06cc05a4d75824a03fa68bcd1704c9315e03d8c5698bf010462f4d7381aa337a6b8c0cb080e026a334c6690135352e0298d4a9adf037c20d80b499870164661406582aa0192640c04f190135b623e81149ad734e40e54d5b8686356a676cced013535a61478cbe9acf037c6b249c3870e270a372c7450dc9359603d829b01690f7603e83dc9ac7016c14e80b49ac30b6c65f4d5f84ca002c0be4d5d9a1a1aba640c22d0572320465f4d2d809e00bc0ee8d2d04c919b6336809a9ab7157c1e34d598cc6026a685c09b0cc61d0c6854207840e082a6abc1411995353e6a7809a9aab013c113802f00c1354e185831e9aa304f4060822d0512332e0278cf50e261a9c104800b000a332a67ac04f0cae19f467a4ced99da083a6a7c6690db71cbc36d4d4d89f2026c668ccd10395352e07381a500e60c2c172817d1a7a33bc3414cd7801a026c66b863e9a931c4c3594d47854216c26a2c1e504011996332809a9a870a842e24d0f9a1e071a6a0c0491a7f078c1004d3d81ce048212fc30b04bd34ee22e84e309a51b2e3a586ca9a7333bc34a4d378e5e1ac269ac057007a035c0344d3384c234c60418d2f8d661c4c33046f580ee0344680464b8c961bd2696c6b3001a1c4c3234d2b8eae1c263a587089a5333bc3574d278cd6026a37cc74b0df131fe3558c7f056518b62fd84e90c5934960dc83309a4700ec066805718f5348616583190621347e0678cea9a3b05640354d1b883a02d268cc0cd19f132e605080a71971345e04d8cd70d5934563a186aa9a27077c29b82109a231cfc3514d0f8d2a343639f86529a13014c1168d089a171adc15c46c98eaa1b22684c02d00c1341e3a2865a98b3176c3118c590e71341631687538c4631643a94d0381a63406022808899ff01cc02981df19ee09843508cfd8e8a1ab2676cced0d4533ee0298cf699f301dc01d80888c97026c325866c8ccf199c04d4cf783be082a63dc13500cd190e01e8c7a8c7b014406182410282026c33186670c7a190c327867919eb0184001812099e7020c159865b0d731d1435c4cf180fa106405a46bf8d7e026a677c73f0cf133b639f86668d7f19a463c81208c93192435f4ceb80ee32e2674c7430ce9339e0308cbb813632ec3274ce58e5e1a12671cc810565331e663869e99c306940904cdf80ae019a66ec7430d3d336e02b806499b31d143404cd78e8a1992669c073050e031c6694cd580a608ac10481c70d3e1d0c3484cd3838e026c668ccbb0d21062603c8188999f03b40954ccd8cf61cbc3524ccb82420184664c675198f1d0c32746718e8a19c2662c03b198705640334cc18c921a9a393c7570e961c9a103c6a701361924335420384060054103418b80f2062a65fc1df0411062e07a818a997b026c35b8cbb8e86198a65cc04301111cd605080a3066101ae02b806a8c9b193439a4cb7802e00941004cb58082318a0f7c079031507b60f681ef0bd132ce031816c9963070c27e4caf8be6328a656c5ff194b0e1c24a44ff8c4613fc6528748995707a40134ca98bfa18b2653c6f9194b1d2c38b4ca38c3218b2650c4430b95327e34486fb8e821bea383c7550e0d327624a8c9b8dee1bfe3aa86fe99330b1c15f80b4992f180c255811f092d3256152826699270a8c1344c9186da0fda228c3d107ed111e22380a508a1323e2f784a108aa11c2646c01300460dda645c1e504cd322602b80d7049e0192643c153190b03b40894a77990a29fc1d08a76990b0edc1d28a7499070adc640c69f18ff1d0c35b46d58e861b5263ec0a50162075a63dc05701aa057c0334c798e5e19ea0f4c1e703d217a21c7c05d083e0e3a639c05d072d2cfe02b80dd18e52ce6079846a96032cfc580848f167131de06a81b302b2075a63ac0d500ae31ce0b2806698e3181430a4c6f80ae035c127806898db0a842d74c5d80fa0d2462e4c6b883631a602e8c67868e0e42632c41b089d318e02b80d900d1318602b8c5a98bf015c06c806698bb0fc420c83d698b7106c1c74c598eaa1d1a62bc2a704d531560f5826684ff18742c0827f18a7188c35a87370e99314630e83c309a9313e3aa8752989b118c2328026989707ac151821e98931874271845d09a126a621884351351) (q (ReplayFast.packedGroup 6 0x18aa131c07304c5019602c80648e071d04381472b8e961cea375c74b0dd5190639f86408d8b1cfc362469d8e7e1a72339c73f0ce51c763a18d588c771d0c31d46e18e861caa369c6e10da51a3e370868e8e371c7438d470f8e3a1c3a382c71d0e091bf638e86fc8ddf1c74377468d8e3a1a321a2c73706891ca639b87288ddb1cdc376471f8e6e1c7a323c7550c8d1c963aa87248dbf1b7c39947238dbe1c8a389c7130e611c4639787108d8f1cbc36346978e5e1a5a31fc7450c7d1a6e3a2869a8c471d44311473d8e9e188a39dc7490c451ce63a386228de71d3431145db8e7a176a371c73b0bb5191e39c85da882f1bcc20b43458dc60d12006c64700191916322800c8c831904006463f8c7e003231dc63b0019196e060804f0cb5331618581a705220c7a0a2c04f033a030c0a2822d005a063432d4cbf80a635a264ac0e700a23382649c19d1b29322e30e8d3a8c5b18643164c6580f6324a62dc07b1929315603d8c8a9897017462d46ab81b231921ebc07d07ad023e03b808e842f016c10b43d980fa0f621edc07d07b5087e02d821e8437016c10d421980b6086210ec05b0439099e03d826684d301ec134426b80f609aa34fc07b18a909b603d826c82570164095413180b204c2099c059026501b602b806c811701dc045408d80ee0232097c059025d04b602c812c830f01e40c3439380ba0e4a1cac05d07290e3e1a7838e8cff010463a466b80b6312a331c03b019a337a1c4c2ad1a35019e1c480670cc62fc2214c22d018e06740ef80710512014c0728145031a00b4684864f0e8618ec33f869f0d5600342148d948cc70cec60281df174e01c460b8289199e2cb43318adb017a09c401981911a65198e5d38ccf165a30140ef8071182e0a2403b80cf013629a40618d5f026a342432787430d5609841378d0117c1194e085845918b110a60bf8cf7197e0984289845f061a18041398c588137033c02c8cc480cf0e240338d611b2e0a2c04d8429173628fc55d8ba1172608b4037827103be098433c8c7e8853069c21480530ca6298c56b8bbb018608b4015818f029a196e68780608ca701c4145830b03be0994329822d19a1194e1458a431a622862214c07105162fac52d8bb915a20c2c061818f005609c4335409b9b1e2e8456b8a63199e2c8c0a4819117d6298c11680c300a6069c038802d0516342432786510ca61d0c3a2873f0cc6196c35d809b010a0ae41ef84010b6610a46c58c0c9b1f0a2c0398d8f173628fc55d81df018608b41388c7a9b1f01cc667828b034e0c2c6cc81df04ca1abc39f8d8e9b3728940c88a189b3301cc5688b1f04e203940c882630d0a05f2667c1b300b2054c6674d6180ce35846cbcba517da1a8e601807106160a540ef86a29b2b01c4072818d02f9358603383891ac2298c19d8beb045a030c029828b00ee033c6af813502a62c8c16d8d090c9e1d0c34f820903b634045ed46b58e6e1ad26b0cd610675364e25a83068d470994357873f0d45340e0d0822d0186077c0298073051601dc0a28d090c9e194c3a1873f0cc61aac34a86bb013609840e582b904de10b45cb8d03175936460a2818d1b1b19ec0e34d6180e60a2c03383891ac2077c6af813502a6363c39f86af04ca0c2c51f8b091afe331c6c64d8f85161a8e3518d8d80a60b6c6c18cbe9aff030c6844d61819e0a2c033838914b62e6c02780c30616357c09a8153163e090401680610c9e1d0c35584ea9abf06cc6a7c0590256033c6a74d53819e02226a7c013011301dc0444d3d80b206cc0ac812a9a730a54356c07103be0c2c13286ad0e8a1b5c0d382db1aa5019e1c48067067534c605e8271031e1aca67cc0e101da1a1c66accd5031e063454c4cd5958e064458946b380e60c2c13286b30e2619843438003010531fe1458c7e99a31abc39f86a300a60a2c6b04c7f818e0aca63dcc7f04c11ae616d86d88d4f09c41378aca8d0f01cc0d3830b1b1a05f2340c0d519f119ee03986970d261cbc3a286b10d02357a33cc6b90d59019e02c81b302b204ac00980668cd734c4131406780b2056406a8066871319e41c48bf1182e2e9c6028b77051206940ef866b1782031c68c8adb031e0b7c09f8cd48cd7077c07381a500e20a24029866b15b609c413086af0e7e1a8c16f8cd08cd70a2402982df045632fc352872f0cf6048409d8d1f16590e261c48ba517da300c5b98071034e0c2c14a81df05ca363a1c4c28b1a321a1c69e8ba116de2b5c03881a701ce0b9405e838917b619ac5dd818f027e19d60d38ccb1a72071a335c03f00ae035463d82e5199619d433d87430e5e1adc36086a51afd0e2605e805300ae076c111827b006a0824353869f0e261d0c33586470cc21adc04d800d010e0adc19e83890852302462d8c0c9a7b0a2c03981df1a9e34f45a64d4f83be01cc029828b05ca364417281df00e6014c145830b1a9e09926c8cabb04e209846a7cd4f0d5d1a1e1458beb17362d945688073034e0c2c073827104c61acc389868702fa063c0c88bb91b13190c58f4d7f80a60a2c1158307041e35c40658c0d167e183c6074d718a820ae26a7c73f0d46334269ec30b04ca1abc39f86a300a60a2c6c08cd1845632fa665c1a700a60b9469e46798cf236245d34c67804a008c1028c9102352ffe030803118ce309a341cd7109f233421c8c0190046) (ReplayFast.packedGroup 6 0x3409a8a730cc6290a36bc6d70d5d29ce00687331a3e2fea399c0cf0d4f04d427246618a661014103400d810e003405b80bd17fa2b1c50c8661007e330c6824661817a077c14386a7159609843578d1104120b4c6828381199e2a620d2cb6516c60e0457d400d810e077c143806717fa00345638a4304e209843578d491a22198410482d3034a33b45b28b5703760e36076812a834b2b1c66a8cf3162500360ef8053050e01cc6818a1904e21ccc13086af1a923444330820905a634246678a35034a039c693838d080229cc639833d068e003401b8a6c9a1328646cd8cf31449340e3218d02860b1a9436383049a07035467f803f19be056468282711a0534165b28aae9a07077c14382611a9219845b28afb155e00cc0c880829a030ab421180b499ff077c67bc07305b21d541388aca99e700cc0414bfd810e2ff40218d1f1486033466f8ced82aa32e25fecbfd1a32290a66dc5790e5532e65b28b5697fb34645fdca25070231ec5284b6585be32fc6668c9489cb00ec66f40878486021a002c083000a0982244c0cd00d110ae38384e509a1021e0438bb9018e122452d842b018e0b645eb80450112034c1dd8bfa93ff193c32a86570e3a1a5c32481cb085a0ae24fec19d031a00b432d49f781a627d61fa808a8e9f077401782611aba0182244c0871772031c68c842b95a2063c138828700e61d3c002875485c700d40ee80831a5e098216cc07304de27fa043c28700ce10ac5688271017a021c4fe822101aa303c58f819101ca00cc041865d0cb219cc68a826103ba2f5c01f8cdb026a0422043cad1017a09c41438087163e0644019874e856f052403041e1807e35ca043cad1017a09c44fb89f5050e190c52d802b197204d40a9816100c22d945fe864f0ca2195c2778d151a0e192416c82e304c2021c15b848903c215ec62c4cb9836a00ac05e8271050e0acc35d8d0d00c205046688b64982f332403049ff83ba1d524fec24114b50d361a6834b0bd113be0308cc9192910ae68c8a5b048210ac63d8bd68857355c1c0c28704de00e40fbc1dd04c207dc09cc69d0d5d019e03382d30272014c1c0842b182e2e9460189fd13fe2b64148830b034e01c40ef82650d5e1ac467e8d1119ca1b6c10883250bf232e45de818f01760604359866509de09e42ca8ce18ea618a265ccc1703be2ffc593829106160b4c13286af1a2208241108d83181f03540af803d19b52ffe0c882fa885710ac19d47518e7a1a8e38d84fa885704e4115806702721a8c5d0838115ae0bcc05e8c05034e01c4144805305a632e4531802b0ea21a846608cdd1a0e195c69386b700c2100415c8ce302a210ac0428c0f181a0f7c5ff8cbb81ba11223a8cc0515ae0bcc53181b305120b4c1078ce1017a069c038828900a605243a88cbb1afd338e0d9819119c32c8c0a98cd181da04b265cc0d502b21cde39b8bdb18cf00fc66f4737817a0a240ed827b19c60822351c13905120e0403382d303be1a8c55d82710e6e0982351c1df05121a8c39bc6af1a2208ac10446d79a2232fa351c26504c20c2c1388ada870304e468c8381182e1a8c5d243819a3204e403382d30dae2e84531838117761cdc0a28b6f1646010c6338157181e0ee46068ca981a60222633c2d30e6e319c5b74381980a069c03882d31a3e2c8c072838103b632065ed8c7b808a354a5ffc5031822101c606475188020e141ca8c088703347c591802d018608b4144805304121a846608d27080218fc19e838118e6302236bc13905123464029806705a601cc3a886d714d228045018ba7178208b40618737033a10a465f8b77165a330402c86571a4e1004633813502ae2ffc61683a718511b5e0ef828905a631ec1168a3f061633141328cfd0dad31ee0ef828905a632fc35086a519fa1a5c3638265061628fc5c980c31a061cdc0d08b09169a319c09a81570396364c5d74c6781da32e4096475185a6319c534822d197e330432b8d1f0ea22cb2633c2d31b06077c1448cbf0d42330467e865704ca0c2c51f8d1f16121d460a48d7e863f31ec13242fb81ca1a1a179c2f30bc20bea131c60f060d04e603382d317362fc45f58bed06160a4409c8ad104e2098c35886db198904e65cd8bf1034e2fac148830b17da019c16980771a32296c061813916ca01646408bb9063e319c36b8b1f19fa010c076826503b207740138bd709d6023c069875099032e6c0d3830b019e0a442758c7b8d621b6c18f468381961a0a633c19d1b211d561438c7a8d670a443594751802e319a3a7c06f19e5081e02982068e9b014c676474b8c3234123a4c03d19bd1d1e0398d2c8e8b0a24640468785221a1a12fc07304bd1d0e14582b88e8301d46ad473f80aa344a09bc19f026d1cee02e8d6e8e6f067c6a84733851e33fa398c61f1a411cbe30c8ca880c3013c03045638c36158a2b0c61b0ac1134630e84d08a4717b4291417d80e205f2104c0530411021e037808684c301cc130417f80e205fa0c1c0710305020e0378082830301c40c0420d80a60832108c0530421082e029820a841f014c107412180a204821e2c07507890216037808488ef17bc23b44758bde11d2239c5ef08e509960398264878f01d41e346298c3218a2187c61f061d135630e84d489a7187426943158c3e0c52189c61f06250c4630f831088e317bc238462b8c32))) (q (ReplayFast.packedGroup 6 0x317c60c803719be00fc5ee81f784ea07da086c00d18062fb45d28b6516e6056406a828f01362b6466f8109807a00fc5938bdd017b0644171409b801a300c5f68ba516ca026c5b9408780720422006c067010e003405e8135021a298c0a6814102922eec5b78b23056706d4668410d826a04345dd8147027e2c8c4f88b6e821b1ccc56b80d5026a08ac0868b6f0e6e035409a82d31a7a09ce0098cde821b04ec3218b22817b021c006822b1742019c05e8bbb033a0434531827315ae09f6015818f0cb509ce029828900e208ac063819d04e6303420b8ca884e730442038d4c821b2eec5d0819d018e08ac144831704e634845b781bb021a063c0e386950d323444362864904fa083c6b8830684fb2e845dd80c7051208ac1398d2116de06740c781c70d2a19cc3498cd90d321924159827d074e0b4c16b835e874f063c0aa8b230066344a1afcba11776063c0ce89f913f604ac070817d034b2ccc187410d851208ac1398d2116de06ec0ce80c700e2014c56b8077019a04341af8155164606340e386950d22344438e81a5041d0d7e3318ad6821b2b5c0668077051208ac1398d2116de06ec02b819d018e01c44fc89fb00a60c5c16b866302aa2c8c072818d038e1a5434986990d22344466c86490e3a324c15982b908020c3c2be80b50d9e0ab435a8c13050600e40864273833a031c6748691038e063c0a2cd1915ad02f6043800d04562e841448067036a09cc05b80bd01862b5c53180770076051402b83a70a6214cc6098d01181109ce0338087001a2e84139835f15ae10b40d48c10885b08ac531802b00c2194433882891b0e2dbc286815316460394216450d80a60a24038822b14c600ac030864f0e3a10046c38b6f036a04b40118c7318121044608442d832204221afc00d010e2e84115827308590b8617782e90bd1043616b82e10d3619c402981db03f6082c31f810d0a1a0d7c29b84590b170d14371442d94c6105c6a944298a2a15c220bc07100a600a40218045008e01845918bdb180e194407281db0ce21a6c31f810d06be07ea139c00d17421a0456b8273005200f401f8b2317b603940c8827b01060424339865c84e700343408ad7010e2e846b9815902be2dbc1398b22874f0b7c64a8ccd041d09ce019819101ca0b7c64a86770ce204220d2c057080202d41568531182505166618b6e801b021c0ef800d04e202f4039822b0ea900360438145157608ac0d2813504e600340a68663147d09ce09a80cf1a3e2c240a484e5147d0696043814515760694139838183462ec216cc15519bd09ce063822b05b22e5c02280731a3228fc1398b0919d6034c1dd8bac84e7031c14480531afe193c32a86570e3a1a5c324808903960ae4069842d175906960a28abb1726021c1158681147e0e0463d8b96828b021c03381a5028a09cc09a813f028e2abc4f88a9884e708ac0ef80c719ee27944f1819d1a0a1d3c50c8429153201243298c8502ae2b941dc8ae304e600c456e83a718d62b7a139c0c7033a0ee40ef80730eaa09cc144805300c2193c32886550cae337468a871d0d2e192467d826503960ae40ba84f70b1618fc395838b082d1d3e1158d0503be031c67b819d037e00fc3298cd50d07055464246538456077c0638cf70512014c66981c708021a5434c8d110c9233ec15c85b30b162ba415686530b5505160d2808700ce3464341814d033a0514021874f19d6029406983bb13fd30e60ab812c93ff2e144ff8c4502ae32124ffc22d018e27fc0308031074e30e46348c3c93ff031c32a8697039613dc623474f845a2d920a2c22d0702067406380730512014c0a28b1b008a02240698b3b13fe1d3a341c683026a04fc0a38a3513e22892341c0c704560b64528804500e6067414480530112034c53d868314f934b61828cbe9a430b7c64a42e384ea0b8a689c0e50211343e2998ade810f2e6c0438bea9a13034c014803113ea3062599c6c90e711d3e052874f074631a45994d03804a0de2006c00d1725320e14485310b72320c1054cff880e3082679c6490571194e2b885150a3a08120d2c0870456003604381df050e019c00680c3034a194c5638271005609843578d0d13e60182676c061005633446824bcb867a10041c58c7315bd194e19a8066834b003403381a50ca627ce0a48b13026a05045ab89f183763342329c1a5001a030c043806707022edc3298b6516ae06ec4f880d3179227cc0ab83b917952ff6169813293e7034c5e480ed008a04ac1698cbf1982195c030803107722f0c6b68bca93e30e045db804501111a160be868504c9194e0d2800d07022edc02289f313e2030c04381df00a60a1c0398b1301ca35fc016864f0ca2337468a863b0ce2082467d826104ca144c3008273061a194c0b980890e3a034c598cbc9080e2f320d2c00d010e019c0d28d1f02922cc25fdc1e904092cc606182d918f62c6a539c42318d106960d28c7b070206d40ef828716ca2d8c0a98b1b1afe193c66e820905a6354c0098132834b31ec0d2474f818635fc0308031166106961c081b503be0a1c68f81a5163635fc3278cdd04120b4c6a7438181860a1c137874e801b021c0ef8073001a29cc1c08ac704e202f43aa4381826a2fec05b80bd1432319c56583810c862a625fdc1df00e62ff45fd8a1897fb04d406a8c6719fd2fee138875494e7) (q (ReplayFast.packedGroup 6 0x33ec20082d30c020e5c5968ccf1782063c04281c907be13d42138c2b089a170c2988c30872f35f422f4385851e01cc02986af19fa3434688866500c233ec200803100560e1456e8c6915bd0e2e0068037000a10ac2c5838b178227f46758b2c8717016414781df00e6014c68f8b2d01ca00b4030864f19ba1c7431d8cfb08020cf41c583971851162e14781df00e6014c18582650d5e33f437a8d0d1a2219946aa806119f61004018838517c631a45f2445f81ca064431d817f010a042c289838b08be0d742c5442b851e077c3228b77061609943578d0d1aaa01845b1802b085519161478d8688571bd45574005801a0ccc00242e58b4e18c20c0cd19157505f619b8b9282ab015c127877f016a22c4164859f0add04de28a852681d7348457d40678b3a15ba019c225176d001601b828f03be01cc029800d000a035c06880db01be28fc5348a43143213ac53d830b031e19ec342826502fa07240018cfd0cb219942138084800b00dc0068067174e28fc0758b930342346455d8005169a00cc16d81c70d2a34441198cbe8067064c584803d0d05001668c8abb01d62e4c0d089ed13d60a3c0ef807300a60b940aa8b090066064c09b80e30cee19f463c86451a0e19c467e8cc10cd20014042810b042209e41ae84590a260e2c1a286f282ab0b9468c8abb01d62e4c0d0803d02aa2e5c6448163175e08cc65f86a50d2e1b1c6c981ca82ab0a3c0ef827504c21abc688865f197d03ae14781df1a322aec0aa8b4d02b232245cb827501d5055614781df05ca06ac0aa8b09181e08841278cbf172e1a8413a8cfd04c1055614781df00e6014c01980e3024219dc33e8c790c7e3304334833d042210041c58c73175103ae112826105b61b5a033c037051e077c0398053001a019c33084eb0ce605544ed89dd14d2290c18586870d6619ec13280eb04f207243588cfd19ca199439c842b0301055614782e302aa31bc5f04155851e0b8c0ef8bff1a961a043498155191219745db467380fe0a3c0ef818f19aa290c5e0803d061609943578cef19962d5c67c81550225198614781df0e6e1984534830b17fe19cc1324661851e0b8c3a38be1049e00fc68e86608e8f0a3c0ef830b0d0e2ffc6a5826501c21abc688869d02b234f464482d3163632fc1108c0e8e6f01fc14781df03221ccc5348d9b02130c2c13281090d611cce69c8b2d007a303c0af822116ca32145bb469d95f6303c1108d81197d19863308b768d27197458946818cba2d5a339c6b1144a042636d81088cc32d9432fc22100d1196e16d8cbe8a1b01646bb406780ce00da275c1a7033a2f021afcd190112290c021818d1449019e006828f03be019c18fcadb03f70c2c0d382db063d019e37a8d1914a229a411286b8806f00345cd806714b600dc56881fb09d62ee40ce835f0056091c32d44eb801a0cdc0fd435f831e0cdc5dc41fb80ce296c01b8ad101722fac5cd8bf105220c2c0fd835b06be2ee2216c0b308910d6e19c800c83f700dc5cd8ad1001a063c19c8bb8821333141698ccf1b0100de0338a5b006e003437a823b17ad00de006806714b62e6c0848bb903f60d6c017803686b7067432d417d86160a446be8d1502fa002c13241fb81a206346758b1e82fb0c2c0d3817c821300340338beb1736194c52d86f517ae0344148830b1aae13ac357869d005e0774072874703f60d6c044804717ed019e0068beb00ce10b45688b9b0a1a04245dc465d85220c2c1af450d95a208845f58c0f163e1434329c33717e114365ff81d903ba2f5c01f8200885b019c110800d01ae00ec034406797362fac0338bb91a322b440068109821202ec0c7819d006a09d4041865f0d2e071a09cc1dd04c204e40fc43ab9b0233121afc19d1b19019e006833700cd07de01981f68567167c05a410998de2f5a04dc0d709c9019e5f58b9b001a2fc41858d1915a2019c5eb824f007e34741798d8111cd019e0ee8bff1b1100de37a8bd6801b019c0068ba5013604d401b8a65029a05040a48bbd16e60acc593403797da08cc5f68109016e04d4601828f1a4600da084c1351806348c56c8109177a051c09f8b2713e22dca084cbed051e042409a8d72813700345d28c0317da019c04d8a651b062d945b98335177a06741af827d15b10d7e0dd835f01a630744fe83b9164e307c0768c3886bf01dc060819d00e20a3c02983ab183a342416b80611846193c1af871c875703040ce81bb00e20a3c02989fd19fe2c9c69380ed19822ff465f43a781da04ca1c4c04d06ed0b5e0dd80590711026e0068bed0466003404d8bbd17da300c5d2806716ca2dcc16b80b70176032456c8c1d0076337c0ae8c1f0076022c1fa83b118310b5e5f68ba516ca2dcc5de819d00e20b5c0aa8b2701ca06341d3815d183e029406c8c1d07560e7c60c8c6918350e9e0aa8b2702ba307c2168ad90066015c147850d074e0e9460d450d80a6199438e86710d22042c25881c8874f10041d3801f18e510b602b828f00a601dc06683a70e3a1a440e484f718410e9e0dd8401016a0ab4611835f882a308216bcbed174a2d945b981bb177a06740ef8071051e198c56c810919be029406c8c1d05ae198460d42d7872204b204dc00d17da035404d8221044a2f74086c03f00d1026e06a800d18062fb41478ba516ca2dcc0ac810d013600de56c80bf183a) (ReplayFast.packedGroup 6 0x29f419b81a9080e00cc53440bd801a0014018828f026a322405e8b0901cb2e5c11281f7030102f600680050062026e09a8c8901360cdc147817304f2036c56d80bd17c1036e0ef822502f1026e06d86a680cb036c147813514f62cec6448be7044a052c0fb8c4515c619fc01d8064806300140188a5b06b605345dc403786a60d442f44031801a001409a80d70e9200c2019c07305220c2c68b4031800a2c7c0188147177100c60068005026a32245eb8b1f173607740188ad117fe194a018c135013500160068037000a025401980e514c6030405c8bbb15ae320419b822703b6301416d803081cb00cc002835b177602ec0a2406587ee022a019c005001a00cc060806506722e4a032c005006602e40608095006e00340328ac7010e024619b8ada810f08c40424065800a02dc6758005006600dc006806504620a7c03b80c50182077c0488095016e014c19b8b13179203940168cb903760b5c39d8bcf178a14dc67d86a10c7e0cfc5e1804713e9020e1a6837680cb001401980c5018200dc0ef8091012a014c006835b17822c4c5e4830b01ca00b413286af1a22190437a833d176e089c67d838318962f12019c005006e00340198a3f00ca2e9c68c8abb017605f2032cc6f172e0b6c1128d2c806700341998032806b2b1c0fb8bb68067001401b8033006a020c13f8065143202ec5214083806600dc0ef8005012a03ac02180b700ca197c5b282d916ed01960ef8095016e0c2c13286af0d62344436d865b044201941d54035810e00cc006803703be001404a8083006a03ae0fd8a68806b02540af8c0f191208840758adb17c202fc01a8275027230ac2908c5f184d03ae60782210202077c1858d4b04ca1abc688869d197e0b4c667408382021ccc04140878066040401b81df000a025400680870ce60c7c0068037000a00cc04a80b702020d7c043c7370e662864041c1c7039203aa019c03703be00140488095016e0034019810b01060bec3568b2d178203940648c2b18de2f8401d81df00a600e4043866f011618ec1fa833d184e318419f8c2885f709f4072868704ff2b6c05d8bc084fb2c4c05d8a98810700dc0ef800d000a0254019810b1a32020c0ac8c8902e609e40728687044a2f820b9c085165a2b6c0fb8be0810b077c042408381062ddc1198b64821729a417d8a248107077c6a581728067020c0858cd50dea09e40c6803284f3089458d410b810608840ef87370216072450c8adb1a3a089401f81788393088437a81c9044a29420e4c03b1a39042e0ef81c71a322b6c0858aae838f077c5348a3502170c2c6658d2904c9020e08581df010a020a085c0eb0e6e346435c8ada81d7077c534808586160b6c36b826481072cb40c68bc08057168c3184005800a003401b80eb00562e84118808315ae0cdc5dd819d04f9020e1188ba101a2105c044402b81d600145d089f9006e00341578c05052a069c11882db1b0e071c5b7810b15ae00ac030864f0ca235f466e8d070412002c0e4808302fe09fc04241c9831e338c5dd410b852a08c416d810b038f076c6aa8cc7041103ae006833301d505d62ee861282ab108c63940eb801a0014531803701d608940e440eb800a0034531803702ea00340028037174230140e380eb17b6322401f824f15ae0b6c06b82791776063c33a8b6f02aa049c45541c7800a2b5c01b800d17420a846098c0505b6069c14a807100a60aec0758bdb007e09e45dd818f038e1a5434c86911a221b7438e820f0b2a0c8a13ccd1d181e0bcc5918191115507266378bda82eb3014075810b8dea2f6a075c2db052a076c018c3050411001601b800d000a042c01880eb157608c401589ed13d60c5c14781df00c2193c66e8d15197e099413082cb062209e459940eb846200c4075833707022e4a075c0d100ee0a7c1ae828f00e6014c66e871d197e100416f8345169900c60188337035206745e64031846203ac147807300a60cdc01880a101be07240ba802b005a2b8c54c83b915ca055c6768ae70c9e101c38e417583be0a3c1c2826500e6014c030864f0caa337438e869719f62cc413e81c702ea2f2c31d4031853e0a3c018864f19ba32fc16981c90376014c039871d08020d141c5c01b026507261478d0504fa0e2a018c061006200ac56e83a907762b7c6358ae281d70cdc118829f00ee0344147805300e60724327871d08020d14674838b072e27f4075439781a233aa1c5cd8716ad0d1602c81bb0169072611880d10391042e002810b001a00dc1a28ba704622aec01580610c9e337432d435d8c9e355437a8b96868b2e9c11880d105b632fc66086570393018401480888217001401b828f00e6014c006810b01a2036c06f84eb03922b6c615802b04620184327871d080e30ba0e4c4eb051e077c185826504620e12085c005006e08c4085417995962ffc58d4173955e2ffc57d410b800a00dc14781df00e6014c006842b0392069c2758a0114060e2c56d802b00c2193c3288cdd1a2a341c3388cbf19f609941698601061a05cc0bc8ccf010a18ec5968513021611641ae86e30a660d121c5c1a709d60a3c0ef8d1f165a039401680610c9e194468a867104ca05cc0438c7b17c107260068037000a10ac14781df00e6014c1c5838504ca187c185830d14022b6c01580610c9e194432a8cdd0e3a341c3388697197e)))) (q (q (ReplayFast.packedGroup 6 0xe2c3c38685099d142e1658aa305ba0c42267c2cb0bee17ac30f80a900fa01dc03d801d00f215bc2b885830bc6142c26f87bb043e133c2c080810e4a167439c81770d622084627862a8d0b01f403d842900ee007c00887a6899f0b2c2f5861f00ee01e4267880d0d4e1a440408aa30c460b7434244cf8bee17ac054807d00ee01ec00e8079085215c4285821f000a1eec2c0808118b21c94267881b0a96205a3ddc6ad100e316422b88088e4b2a8c16f8ab48bb7176c259c6fd08e1114e3c3879b0bd6187c25984530cf61fb439c87290e0e1fbc323c1771915114e25987bb07161e6c2f5861f0f9215fc31186d305961ca4229831102ee1f02229c72907161e6c25984530f920c5c32381770e49191e18b872907161e6c25984530f92191c392c6b11a6e152c40d464787161e6c2f5861f0f9215fc39c87071915143e2ee857088a717ac30f87c90afe1ce438382cb0bee114c394850f10321a9c645450f8c3e15fc39c87250596097428781a50dc6158c18b81770b0618dc35844538c3e15fc39c807d00f2204c12e850f0dc6191c0bb845309be203a3e4c53d0fae13d42f580a7013a01dc03d84b502c11a76408882b0e5215dc12e881702ee1b8a29ec07d00f610a43e444b38f360e2c259853c82c3187c2bb8b3302c114f63e4853d0f9d12ce25985eb0c3e1a7431186d30f5e01ec27a85eb014e027403b87f502c30b2c12e81a506260b745538b71031e06445a98af502c2075a3fac07d00f610a43eb469d80fa01ec214869c8f4f0dec1fe477f83262d023aac07d00ee10fc1fd475380fa01e426e46a78d4e1e3a356c07d00f615dc2bf86ac8e9f0f0c268474788ae11ca394c07d00f21ca239bc455094a11ca399c603023e12940828497193611ca394c46109bd1c3603b8079171a2c0c0c98ab48dc7187c03d8079062627a459946d78aee097418985630d671ca436746b190420c643f7417982f2158a326c7530c551706379864d0b811ab6406842910151a9e0bb88188d3b1e6c2bb87d68d2701f403d80668d231a44417857d0f491a462b985770f4d069630f81a48d0f15ec39e46858da60c4233dc07d00f615dc2bf867b0ff11a0e22783fa8d03139c269467b88521fd233bc07d00ee0fea33ac30508e119ce2ce85ca8717029c1c5467183222b22337c2a303d60862332ccc90241198614e81e30492086232fc6190aee164439587570cb106962bb825d0349197603a840d0e3919662fc862a8ca706d405a465188460e52327c29b18a9191669584d28c8303740678a9a87730ee41d78b808c771c6c39e45bb80f60a9405a40e781c6039c5434595809a009a2c5c0b3014a144e10c84eb802a01a2272c5bb057113560db80f50265022e068808a88bf12fc30b442b89fa109e38d875a882f181c309411d81de061a08bc11d0026045a1fac5e30a4d0fce230847e86ff0a9c62a437586ea005c1bf43eb808e0fcc1d5c34906ed0e5e2308480870b118424243838b0618a21c0c46106bf0db4242435d8dd61c5a1adc4e90c510d4e1298515055616c21a2c2c30b8d0a0e6298282867f178c2948527009a0d2c1bb433d85861732192c36d0a550c7e23983058dfa1cf217dc5150ad50b8e1e884d885b31be4274827f8e2e13ea13ec519004d09e621982278af60faa0fdc5190a2e009a0fbc46109b107260dc8186838f111428441818b4a02d20bec1b9001905e639486f282e703ec0c3415f854a31520a2c5150a5104e639c86c90625042e376870c821301d4037843307d503f622b84d481d70a9469240e58012082a06dc075081e1c7205ec013040102ee1858324817300345a8409b8076022a048c0f51a79021e0db80f5030d021616e8120806b03bc018c1b1030d00360c3818901fa1362002c00d000a00c401a8a63067205345dd4065859202cc2254035826a035c19c8bbb028e1d245914031800a04d40068031013600d406080b900ca2e4c0848141010a2d5c4f88bc080cb019455d8d1f02922c22032c0871a3e02140484035813602dc002813500ca00d451f8b930176139455d403580ca026c0188005026a003401a80bd028a290a05ec09b016e001409a8748806b0a3c09a8139191202dc09a806d19be088401d827d017a02ec01a406580ca036c3218a3e81b7057c032c031051e001409a800d00ca28fc5848c8901c9019604d80b7006200140068065066e05e4147813501d6322468c817301b6042c13c4179866e0a3c09a80eb19122cfc01d806d044205ca032c00d066e026c00680050062019405f828f026a03ac6448179159608940b9417980623464075415f8062003419b864301d5026e002809b06b6057c0a68b9282bf0d6c04d800502be0014018809b06b605340428bc082bf05344f9410982920534589408584620212043c337051e021c0a48b2c813700c400281350136042451f8a4302720516075813f13e228d209cca43028e2892084c00d01ae00c400281350e920422042c28f010904260848b93028e2c22084c1351912035c14786a719aa02f41718b1b028e2eda05eca99028e2b1a04dc031051e077c002800d017a042404d8a3f066e03aa04dc09b161204ec0a58b4d175e140c63b410b829630b205ec00d00620a3c0ef80bd0213190c0848a3e81d70a3c0ef80ea82130cdc0848a68817b003401881df00a6001403280bd147e) (q (ReplayFast.packedGroup 6 0x1d0620587408e7f0a4c39f47ff84962042244c1650ffd00ee01d84888d3f0a8c34f481982b631f240bc43309f5205630c86f28ffb0a7410e467d83c6086a15bc2f30ff900b616f81410462038c01682b702420264049820f198e018215bc02d046219f463c8cc10caa083c04a82b69027179c17c4811807e34fa407c131074e05ba406c0d30119202e1378c7e8423077c10847ed8092046a338c7ed0ce22e522fac5ff0bea17ec4e9414b82962872404c54d0a86154c4e547af94ee0ea43d740cd83b60a54104409b819a026a403c46109b5200e0f58c6490030a5416d874c8fff035403647f98a360f3c2b547f783c6087a3fac29d04311fce02380888fe328a40a08afe8e4b14dc39247ef88ae11c2111c1db04451fb60c9818d15791fae1da83bb18691fa60568019030d1f2629387c58bc612123d4c3a10f51192e00c800f023612ec08944378c9610da3e0c1df040d1eee1478cfa8447088c3b147b594f60f9450d47af87760ef461f47a9873629ba3d3c7a71722064456247a78326063455c45f38be618a23d2c3d10ad51e8e08d81668f3f1e7c5108a09031e287a3cfc79f141a064451e479f8326063450547678f3e1d9a3d0c45519591e2e3c5878e875f0ebc597478f80b2015c3c7479f80ba015c1d083bb14f11e7622a8470891f017402c8057150628ec2478a788ecf1d9c30b479b828628b23c7c7750f1e051c3c8c13f14391e3e02c877500ae1e36516813b14411dd60a6814902822bca3b3c767026a01643c58775028205345ae478b815a027c0eb477580b2015c51d813f14911dce299853118851d9e3b384bd093a105c3ba87730fed1dd63bf878b093a016c02c86130eea17dc1c3882d0632200a3bac317070e20b43ba88228f17017402d805917060b7c5fc47758be21dae3c48ca28ecf1dfc24e87750efa105c3b3876b062e1e2a3b5c05b00b217dc18c876a8f171cbc3c4c6a30eb51e1e37f8c968f031eac3b282fd0f251dfe30286128ee71fc43f58455195a13ec37fc6ff0e291db602d805906560bca3b4c015042d1d8e14482068ec305046c2475582ba04b239bc1db0e4b0a5c105470d808201aa358c34907ad1ab626681828d3b01440d68d2684230a3c108467b86e60124295461583aa185233bc4210aca0d541ec463b8da21c3c26946158882142229ec86b117a04144a9450f909e020441c401f8102007a267c609065618d2237c5d708de148a23ac51508520dfc2b543ab87a20ff21c5c5290a4e01341d541618b02020405cc6f30dda0fba053c4e709a1007e0cc8c9f08e90076023808e802312f430a40058f6a0e2c05c801d02c2133c00280110c2a143c00f87a480231e0403e801b002201e425c84bf022a1e7c3b18455020a047c3998af115f6133426e87a0803f156c1c580ab0152029c30287a30b620cc43d4859106322dec16f8bf4800b133c1c580a9014e01ec002801f0f1e097429e86150c0a0cc43c883190d3914f604e801b002201ec25c84bf022a1d8466f811f15ea0524517401f813a01f400f801b002201ec214850f0f1a185425c84bf0f1604543b08cdf06f6047c1b28af7029228c2002c4cf071602a405380790d5a132c0bb80050c2a181428783310a7a18ec12e84ed106118ee03d807917320b6c5cf400580f201dc39280810036004403d84b9097e045433d85030a7a001433b880d0eda097408f8b46800b02740088cdf00fa007c03d80790ab610a4342800506f61db408f863a8d5b1ac4356825d0e1a143c30a84b90d0a1cda287c07d00f6143a39bc38b00ee006c00884bf022a1d4c40788090ee60204082811f15091c3603e807909ba2062358c753062e1ac4371c6050c691ab626782cb071602a4053807b061e1b3437d869d066218143a98615097212fc40787730d4f041439b469d97d20b7c5b5416182c21f8a00ec161003a1f8a300c6010a223162348c5ef05960c640d2467b80f201dc392870d05be1dfc578463b80ee01e42a58809099a28ac5a783af1695152e2a58ab107c22aaa2a5c3e307ca2dfa00ec0b9071602a4053801d00f21d4c3098605043e0cc42a5853d0bee0c6435881770f2117de5bc82df17e5152e2a5881509d220822a5c4e309da20a229ecb5105be2e72267c0a9003a087a229c4330ea102e603e80790172114c26787888a1718ec27e44cf82ee1fcc3ce867b0c3e01e464584e30e1e27bc39e40b982c21ffc1c580ab014e01f400f80790f12133c0bb850b097218543028c73100213b405c8bb5091e2eaa285c7ed0f1205dc3ce809d0036004403c850b0c0a185425f8769022a337c0828a1f02822bc2285c80102ee01dc03d807909da2e8c55f825d01021fe434287e8899f01f403c845389ba1fba0b0c7af07161e6c0b087290f0e114c3e044a383a605a2229c2cb0bd6187c0548077003a01e40bb84a30c461b8c369850b062209c413a82db05ba2d145a184531691128e236807d00ee16042bf86ad0a7a0ff41b6869c88a7092410b41618f360e2c3c3845302c209742bb82cb0dc605dc3a9880e82c309742bb82cb0bd601dc00d801100f60694371816105ba2a9c0c7819116a62bd40e9811482c317ac053809d00ee01ec251816088a7114c3e2879b07161e1c2f5861f00fa01dc03c84cf0a9620342c080810c461b4c28584dd0d4d152e3aa882f0a961fd441544cf8f36) (ReplayFast.packedGroup 6 0x171c294841d06a51df60268b728ef71c5c3ab84fb0b6e18a23b6c07b054602d20f8c26b04ce07c42b547678a2a15b2247c59d0b8d0ade19b8166815b16742b6402d80ba00b415b87b7015a11b625e8c70815b02b43d5805b00ae1f7c17f879304ae0b0c2a987d8856f11b402e802d00b2015c00c800f0efe13045e140ad8eda00b202ec02d00ba1db43d5405d805a1d943e183010fbe1d9c63884e30f7a1fa4261402d805a15143e5402d80ba00b409a878a80bb00b409a8bcc805b00b43b387de805b017401680ad0f8600640078bc9097a046a056c05d005a12743e1805b00b2015c0b381bf015a20d45e484fd0e2a313c3168317178a0ada056c7c30fca1d9a02ec48f0f8500b63e1805900ae02b40b5802d00ba123e3bd877d0ecd017625587f0805b016402b816b00ba016c25487f10efa123c6208c0117162c04299802c815b0064007811b0fd2207c3b387c30fbe12a43c187bd015a00640f78bb502ee1ec25e6c019001e044a3f4c4610fd12f2e1df856a892b115424a47e589d21f9240fc7c309d2207a3bec4e90ef92f2627488348fd31fa426d4bc580b601645b3c2dd05b62d9a5e1c11b02d52f0637c879c89cb0a3427240bb834e02ea300c61b0c011afe02886be977b0b6c0664bbb807e32aa390c5ed0e41045664681149773012c1bb4bb781ba346a5d8c4bb090106062d18180975f0f2426c4bad865e0cb405a4a038976280a5d5c4e70e5d01de03b807d07f92ea609282f8974f0aac2e34ba58bbe178407f4ba386da149a5d0c37115b52e7e28b836b0a4d2e7629685290a2e0dda5cdc37315b52dae28a838b16d527ee28c89fa973313a43a84ae795ce029a5cbc04904012e561b5846309092dae5a78b6a96e701f45b949018aae15144804b93853609aa5c8c9db07b12e0e14d82a10ad92e0614d826695ff028457f4b7f836e04b25a0c5150a522d045bdc04d0a4d2de60f2826c962717940f38b1296ef0bf449847f18fe2052409d8a38825706dc07a812a817b008405e4b738692009a5b7c34911560f5a5b5c2fb0a2a2d1c4fdc015004a27ea5b2cb4912212d8e0dd8b5d81f204ca5abc167098d2d4e154821896a30ab42d84b4f8a2a0bec2b881e5168d1d165418c15184a1d146004b438b9a2d0c2e34b4d84da2d1c17d4b4b85f203e42f443058bde0c125a4c93f04ba262a5a3c5710b42099a5a0c5150ae2351429442cd859a2d024fbc04713ed2d1605180a50b612d0e20e844896830b3c01347738ee62fe24d6c2ab0431209e27489ac903f209c271881e967f179c17a49ad89da26b2599c247048608cc52b40f181e203cc2f444d189ce1342019c1df00652cc623484da91371284257889a965b0d1c1c94b278a9a263a591c25718ce094a4a1c36312852bc65788738963f13142834a6988ba29a2322c5fb09da117432286288883110421c80b494a3294449445d98bb2134a4f1c9e311c929a6301811f14d2134a085c10b07d110ae2158ca294d329a424b4b1b804a11aa589c527161301341004aff8162112257dc2a70c6d2bd607c812e8f0f1e1c27d4af381621132506c7170eae2832268c27f09a12bc638384d285b312c416c8c8e95d3130c30b4ae78e161bec3f74a0d8bf613a45064ae589d226da571c3610ce92b7e17f88d695bb005401283768d03115c3404adb83fe14b2341c51903fa14aa04ec07700fa0274055868295b3115433a49b1894e128425689b0959704b41794ac98aa6150c4c24ac789d2138c4b54abf855e0cea55ec4c708fd27a64f483fc95770a6c1344ab986da2ac61a483d8955712f430b491d923a15dc2b9891e954713a425487890be518462ef84790c2129f620e844e94f707a4100435586aa149a48ec9d50afa247253cc4e91961142e0e1850a94ef0d241ed4a698e061c2a51aca350b89299621784fa94c70edc1d883a518691c9e28c81fd0a511966230804d009212122b0c5910ac21c9c32c47218afe1caa259c4b30e412946180886a941b18a450684fa947716442fc862893df28ec4f74a4989262a7a521c5df0c6928fe4be8a3d8a7e261213ec52d0a520dc413e4a3b9a86173251acd470b9911c638d87050dfa17ec22a84e908e128c62ef86128ceb17bc33a4a2f8586172a516c43f0a1128ae21f8504944b10fc2e24a21858a0af405a4a1f8c0a18c2506c4250b061712505c045011d280e0e985069403160c1a245618a2216442b043ed81020fb24ffc5df09b527f6040873d0dde0fb24fdc3770a5527e61ec88ab883222aa4fac41907b10c16182847693e713a428549f1869e107c1ec49ef884216c247cc5570a8a23e24f6c5fb09da1d2a4f5c875060224ca4f4c3dd08320ffa4f2c07d08fe12041a48d7884ff1c2413f49e3860621d24eec60905e9276e1aa83490a4d26ee1ac8526831706dc0c549b987fe037422749b78bf2162431449b5937616244da48e78b0e16444db48b18b0e16444c140a788ae029a238c471092a0e6427d48ab8842172a407c80f02d920e62c289b890630d94647482f8bd617bc4ad482d8b121962415c1b1016920a617f885e90470a9c2e348218c3e186c49e4033834e00ca3b0c2310ec1139606584e481770a4405d481b845e320a408c0d90e911d1606187448f530ea43d446ad83521ab2399c4550e6502160d58084821315ec084425f8522097a3a1c0c70e85))) (q (ReplayFast.packedGroup 6 0x2aa2000ca09027a03040cd82230ec2001c0008003005e1afc545828d05262a443278a8e800f04f428987610182066c2778061000e1992277c7f5009e144c0cd80c10ec213bc6738a87053206e45494769814202bc3b445138a262c0259dc2431521144e11080a1015e144a580c24714112aa605782188feb053454481b302822a12191c3230edb189c54f469d882a0934548828d0b72031c679869c8ec30b4c057821c8dab1b7419146c18b720ae233cc55f15522a622acc06914111236012815503b912260dd8132850f1f3c1438a8f050a1cec54b848907522822244c1eb07f10a1e143829315222a8406f841d1ac50fe612687f4874b2a6c15acc4b152d08360ed8533041902460488c1e83bb292454b40918122088406a823d021a2a2a048c3a50f9e035424681b302b216dc54a80911522093414e8d6309121cec20f8a9d07f22cec5f8409181aa1f3c1d2848d0d822a840ac85b70b720774048855883bb2a5420d8c4681230e941258a8b0ec22a4c14581b30f9e035402b80b50eda0854547809104de077454382b50cf2097a360c2ab18311566580848d953e0e943b08a93150a06ac6208aa10532189c24685590d820b7436a8322891b2a14244848d153918f66328c608ab30e943b08a93049a2a4416e863d153a050c13143a5874a156454e8bd5187e2a5a5eacc1d0ab331fc1d28bd514e62a5a1d2c5590cfe2a741db83a50e472a6c355cc6b152d16de0208d728ab32a542ac83b11539156655085b7152a2a342988c79044205943558a8b0a421cdc1d686a915361c8c28185591903183426346ab82ca07822dbca950b6616dc54d83b1153a140c355839b152d31fe1d88a9498f3122454e83b715360ec465a8a94987330e4632c01700d11d863b08c1f983e2a5a629ca9f09162a723b0c05701aa06d43e782a9016a106c54d83b7153a19fc34fc3ad152918f60d5828b18a628240618761028209045468cf50dba192419182b90c4a16cc34f8a8f00e618f4200858d15420aac2d74c5381aa059433f8cdf152a005c6258c47875a2a6a621c155154131062468a9d187f31d400b8154987b156c1344c398b1631ca61ac05701ae02d2618c4f9153d30be0d0828b0e3930b60c38a86852301cc14886668b2b0a241478a911ace2a3a1a6c34d0b2930ae558866698530bac5464c27950a30960ae8a9c89d713ac611c0a514ad30862088a9e8413002c1044b0183660564580812c983f2f5460eca9d0cfe2d6a609ca9f09262a125eac48b153d0e661d1839f0732282454e867f15292d9e1d18a0896c30a9c210856907b2009413447698ed201a25adc39b15291f0603987c09563068c54f45bb80e601d45478a99083216ea2cbc3f11561002606381a30011088e20a8a9e801316e4298822f0512088c0398009151e082c15286a904d61b7c2ad859684470a24103822303be2a2c0af8a8e95530d3c6254aa5871e2a62112cc6f044a2a2a015c02b01690b1616285cd01b20962523cb6704391e6e3cd8a4702822d6a3cdc1510f3509d6552827504de2aa2552caa504e22d825b3c7f704b12cee5b38b3b07ca2a6a5b3c3e707c22a6252bc02518e5038e07186be86fb01341be4a4f8096046a525c1b901fd17de0208068870708f41238a4a848b2d9c2fb423f8706171a11cc239048a2f5411c8245149d08e611c823f0452295a5eac22f14951e465c1878d8b42171a3bac7750f221e32585c3ad187d2c1e1c58374958312e430b4ab386721e3a508c3390a111f3e3e78545142102ae0e9833a815301ec05580a90b612986609863494bf05dc55946718ce22c2a03bc36d00ed295619c85cc942702041f747eb87521faa122c235048a08fc5ea44d388ba134a508c005082e1f8a0c8c19115811e9e3d38b06941f284452a8a0f04de284a52ac27104ea293a290ca8b0a422a52526ca550abe297a508ca11149a09ec53047c586da1f14192446788ce136203dc07b00fa10a25e2c2df1789306e1e5856a9833108c2864c1386560012608c021043d303e2d285c689cb0af410a82568197032c2724c0d8bfa186418c864c98131fa43fe85c696970bd417c81bb169604b2603c0151a053016021808e98070db423f4bff921a24ec12e898097fb012c23f4bf98f3a115464e4bf786320b2c187474f88ba1d3a079c0ef01e6136a5fac43f07ed083e16d820e97e7064c0c68ab4841f0a541074b3f8bbe2cfa5f8c49d0c1e185c4784bed854e09a25f5c41b07292fa6121823d04662f525c7cbad0c692b0e2f7872a956f2adc0c8818d15852ade55b8193171d2c1e5838a9696072c0c5464b0b953a2c2c0c78b16961b2c140c78b0e960f2c440c78b0696072c0c0c78b0c97cf1a5c35e414f827e05340a78a3897cb008462d4be388fa05b25f0c46502590216677808497bb1a5c0e54bdb814202c42254ab188322ac25ebc1871793004c5e44bcf85960c423c8c147037e1dd43c84bcd85d60cea272c28d197a13925e4c02306f12f160cf8d6b02412f0e25d850696ff0a1c15c4b7381b201b2580c0131a3922ae0f582a3042d20d607a8b7e84e704c409780a104e5207e20a859a8fd30aac10e47e5837604c23ecc4e309f91f2e15587f68f87013410247bd8bc6136a3dbc527168e0fc45b547b18c3219323d5c8ab0b3e15aa3c5c1cd0f070ca419d43d587aa13621a9c2c30b9a) (q (ReplayFast.packedGroup 6 0x157462c40c1880203d4543802f153e14dc0d487c0817700cc54980e701ea03e400380bb1536106427081c11412030c0608a91066e2a220e0ca87000e2a6c20c8a99153e1334550809115122a340038a9b08362a5c29b88c90382066c44e41a7845e2a4411882251411025e07a8a87012e05fe0d48a9e812f004c04b841f08322a5c54d80a507460e7c5048c2519bd025e07a8a8700e200bc20080e7151a014c33686e9012e0084134809995321004038802f00a619b4374855b05f602642668a9e813310040118013078e0f141a083df06f22a5204bc4010042108c2108a97153e2a642668343013100ce0738a8d00a603d45438071005e038401081a7012e02ec1318ce50066100421184210cda2a5c54f8a990dd213343568343061605fc1e34235800208bc11a8a91186a2822019c097017603d45438071005e069c0738a8d00a6008c07c82290cda1ba41318ce501c2008454f803315321334356830b151e09a4147c55b078e0d0c1084033950e00cc143c4db07b900ce029855b0ad200cc54742638046025c07a8a87034e01c401780e7151a014c05d866904532a7c208821182aa2a5a05dc0190036000405b8007016a107454d409781ea2a1c0d380e7151a00bc0708019003600840008aa1017602dc00380b51536106c20c8a97153e2a6429b8627099a122c54e80970e5a1b9c40f874102ff156c1348a8e812f001c54d8a9f08322a64266809719ca1c440bf84f309ea071440c8a8881772a8407a8a8700e200bc0d380e7151a014c1118d270e2633040118a9f017614dc1c98a968177189c0738a8d005e008440f855b04d22a3c10882d301ea2a1c0738a8d005e00841348a8f05b602ea090c40908260e9205dc1a700a601c41858211132a1a9468886db0cce164c05d40e782422a5c60882eb15260bc407a8a8701f2006400d800101ce02dc00380b51536106420e8a9909c22a8454f8639099a189c4e140e782422a5c02a80f5150e30441758a93034e03dc07c82f10bd20b4c038802f01ce2a841148a9b080a349c36e8021198a2a3c2b38bec845303d45438c1105a60bac5498121152e039c5508019003600045db841d016a037c5e640e780aa069c038802f0042104c69386dd198a039a090c0f5150e30441758a93034e03e417882d300e200bc0118155071e31cc5508a990802106c54d8a9f09c218e400384cd0c4e207436a8d26813330f41e3402f80420a14114821f005e2a5c11482850042086404c8a9105162a4c1758c12813300041268a0907760a1c54d402f8452026404a828501c2008413182d3051e2a4c1758a8505222a84149828d151e2a443278a8b04320fe41108a09028200bc60b81208523008c0aa428f80460a64621426384520a146084229951a0a54549828f17ca2a3a107c2971542000420e8594841b18c42ee856a841301440298c29150907e6211800105421f3c61a419b952e2a7c2458493184d03361508d1a818f0aa419d40c580020a141468c3515210186114822f151631bc5484007818a0324148400180022a5c05883948003001c54d8b6700022a3402980071536292454281b31512032420281b7150e01c40cd81bb15260a543338d1118a6057403082d304e501860008a8d0142319c0368a8b04420332003c001151a08cc0034029802e337a003c0c700522a440308a0900022a340588c6f15162ef454981bb150a0b7c1068006818f02c40638a85153e124c00340c783762a4c0fc80c7153907e60008a8d03762a4c0db8a8700c2282405080af02ba337c35c801501cf099c54740c78d4a1b1c0308a0900022a3463f8c5f026a0b6c131402980c228240488a89018e0004546822f033602c4050848d089e13d40148135041207e40738a9303961a5436282db041e150418340e7826a13d40488a89018e000454681bb03722a140738bc483f304d40488a89018e066c5ee86a4805302842468bdb00022a34144822f00c228240578c5f19be319c290852d002a005c0148a8b03b60ad410586a10d3607e41378a8f04d20ff42b48aa10b72272215ac533056912362d98208856b318454b420980022a340308a09045e082415a82af04a508260488a89018e0004546828903360284633813505721aec35e8cef1a221a5c0e58a9f09ee2a740ae8a8505be082409042b580c228240508cb500d22a5400b839b0569097e54c834f02a902162e1844e80c30ed41d48084800300040308a91049a097c5044407818e030c148ca8901222822030c25f14120a440308a968523024415782910675018603080b1015e295c10f42918376304a13bc28d0d81097e05883b5152a0ea46348a9680c3018409eca09076a2a541dd83a90e4502163558a9480c30004048824d0f05001e1ca8a96800300040038a090ed2049c050806c800f00040d98a89029a001c00081b3151203040278a9f03762a4c289819b014202bc03086550cae343434b86c70c92021410b88ab03c62a3c545880b05222a4420a840705922a842e18a9a810b00040d98a89153e144c0cd82d3024e0c1c0e584e9099e278a003c0af005e2a2c0f1821880030004554400382822822000c0a1002a01a45428a0900060004542400382822aa454481b5152606c40738a870a26277c4f081d903c607ac5458a8f061622b40cc868f0c4609dc12f80850d5d00060008aa1091a) (ReplayFast.packedGroup 6 0x2a342758a9f0b720abc3e780c50b06013c0488a8900ae000420a81a3000e2a4c15480b5042e03641048a9b0b921e5c0654007882a189c3a185990dc21ada001c7cf018a02445448a9f0346002454980071522101c2dc80030e85001e54f80091526189c0488a89034610543e780c500ae000406b8d65151e1eec3e086a9000e1b7c54d8679103d002620a87cf01222a24000800915220a7c61a400380a61f3c02b80030d761adc68880db04161cdc54c81d915160d3c01f8026809f1f3c02b80010442013c548824f049a2a2c5468055012a024c0038a9b00662a8429887370d4a1b6c04c873b053e2a4c16d832281332a5c0008003153e124c542819b025901560278a91049a2a3402b8055041e0a5c54d8aa103f2048202ac7cf0002013c548805700aa2a8401981f902422a6a02ac7cf0002013c5488055186a10041268a8d00a6093c545822101222a2429887371a2230ac54685310f9901560278a91049a2a34110809115120a14150829f05362a845498a8f0a62068411187c0809f08843e780570002101c0278a9b01b2015420d80b5050a026455080bb04962a340298531018609dc54f86bb0c92105468880e51a4d02ee04c8aa10f9e015c0278a9b01b2000402a841b016a0abc1108091151602ec0638a8c817716e4142840701222a2429881db0416206c688826f0d762a3c3a182a5152502663e78057009e2a6c06c800100aa106c05a82ad15260aac54682a7151e088400186b9185901560278a9b01b2101c11087cf01222a2402b8001152e026402a8aa1083a02d415582a7055a2a345478a9300e6077c0d08c210ec5015602a8a97009e2a6c1108091151216e41468b5b18be04d454f81a302f62f9c0664055809e2a6c54b809909ea015204cc0d90f9e015c00085330a5e2a3455082ab1a35015654b8099150a013c54d822118421f340488a8901762a4c145805501b2101c61786b702f609dc2d98a7d154102ee02a80d9080e1f3c0488a8900ae00042dd82d7154216e4146841302f61adc558871c81330abc048833b01222a240cf804f15360364203822100ae00042dd8099151a083c29982df18421d3204cc00100ae03642dd82210f9e024454482a9016a2a7c20e869d1541013e11080911512039c546804f150a067c09f85bf080e024454480bb03961a643248b7f0e860264547404f809e05740bf40e7800600040738a850eaa05fe1db8a9c82f7101c15c40e781ce04861d08a9681cf0244544819f0512014c2df84070442039c68584031549039e03a8aa481c3036431e40cd880e072a061c09115622a22060c421054230d205dc09118622a2204cc1eb18b62a4a04bc5150a55013e0018001025900ce06f80cc805f15a45f6400380662a140ee802318e6000c1698033150a0084059821f05be2a32001c391153e00cc5428401035a106c54d800701c200bc20f8a9900ea1afc09a80a50026337c00140338046013c55082110066013c55082a115220aac546822b055a2a4c1538a8f0cb600cc0278aa105562a3402980f5150e0ab454982a7151e0c2c0ef82a11522101c04b80b300e200bc07080230d42344467e8cd90cce09940c1840b0ab60262027c0bb0d4200cc0278a91053a2a3414f8a9305362a3c0608a9705b61cfa060c03301660e4205dc0f5150e00cc0278a91053e2a4c14d8a8f06160a7454681df012e02cc01780e1004633f466c82650306156c2af809989960f7454c404f806602cc01180c301ea2a1c0198099151a0aa454982a3151e0c2c04b840700e200bc05d8a09009e104c33486db0eda0c8205dc03301322a341548091157d026601980a300260264110822d0ab10266011812100a6101c04b803301ea2a1c038802f0046349c66080991526025c07a8a8700e200cc059802318e62a5c29b8800813302cc1528a8f03be1c94061409781ea05fc54340338046025c06180bb1532026455080c1003600640008097016a02dc0198a9301ce2a3402980f5150e01c407c802f004614dc20981a715120674693874d0e260a1c169855b0b36189419840bb81322a84060801b0032000404b80b5016e039c546805301ea2a1c038802f0042103c05d862502f62a5c29b81a71512067469387c10e262a3c61e859a834f0e6432040bb81762a5c0bdc097072102ee04c8aa101ce2a3429b81a68133030400d80190002025c05a80b700662a4c0738a8d00a603d4543807101f203dc0178023017606a42ad81c11532026411485e90ace0cc454782d303be32fc3508d1119fa1b94333826502f60a3a04cc0010066026454941c18aca02642f441a98176025c0198b511525069e060801b0032000404b80b5016e00cc54980e7151a03d4543802f08162a7c03881a90e9a0b4c19840bb8182006c00c8001012e02d405b80331526039c546805301ea2a1c03880f901ee00bc011862f0bd22a7c0d480bb1532103432e84cd0cda1adc374828f0b5616cc64c82b91521030e6398a968183006c0738a8d012e08d205dc565050d026631782ef0661025e0738a8d034e039c54680bb012e2a3c07a8a8701f2030454b841f08462a7c2708a99154206a4266855f01322592060c0e7151a02ec04b8a8f03be100402980f5150e01c401780e113be27840608aa108422a7c54c81a9099a0d0c334866d040e339437485350a721ab41e3830d0922))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3a13ec00f175908360078bb68303003c0c041cb801e11020bec00f059904f6007827c8233003c4f240b5801e326204fc00f0169009e007802680cf003c626405d8b3a0f4403387a503e21774152813c80b71674106405980422c6a021c3730cf6121200ec08f003a010c242405787a205f426e40098c0a12e40078753001218c2016c36708fd00660e58a14801f003c016805907060e7a007c02d00b20064007805d02320eac3038781013e0ebc02d80570672095a1d7c02d0f1e1ddc2a187788757184c02c439f8c2e01661cf800f003200b40898ab300b1088e22a8222874b18bc19d439f873e015c02d82570f250e7e3ef830300b31d94016c02d03a6016402b839f0c96059a04fc09f00b6185c16184bf16450e7e02c805703a605b21ccc585003d0e462bb8600870712e402e426388aa098a1bcc5e305c50d3e1a7835b8a9215444e5434f91f614fc47f434786da1f221a1c0d502ca17dc24343418a32078c294407980f220aa191c95306c22512104cac70412257a190c08100010c7e318833086370e6c5854311989a1212187c287090507062a581c1155e0f9c5c2430d88f62ce2004c6350a0e0024282430b8fda293c29543078c0e0042178c4450b950b7e30c861f134d0b6e1c387a6841313b44bb42078412081a15ec07300de2b5215cc43f0b9a0fec06882b587f61fcc1fb42b39806178c19242a9859e35d2151c59d0c610a7e06a810c83bb139c0ee429b82ee115c112c63b179d07760bb81dc8187030c1548224852f323452740cb8196219a14ac873118604144ad419395861c5c2f78361085e12c41828501032602e2149c6630e1a2dcc1ff4291887e1732147c66b043e0aac3b3428d8cee13620b9c1b902e50a2e28a8529071611d207bc0f709110a2618c872e8177138c21780ba850f043c0888026801303740044285894211c2141c5fb06b509de1e68466810b037c042427582c61d22060c07d018109be31285f484cb015c5dd42638bde176a12fc32d15f50936256889a8497153c47c423f868e0d44242422b809232aa114c113022e012c1f941ab839a0cea028c0510356349a112c5df102500de2ee85e5006d083e154821c8417111c50240bf89d21daa00fc0bf131a007c4b884e9041608a44c4420b841e262c05f898d041624b42fe82250b06007c4b888c1045613a41ad875b0e3611c46588957155621ba107c01f12e212d405f898d041624b42fe84e9041d082e05f898d082e262c1128583003e25c455184250aae082c2e642358432198428c8528844b0d1446f8549130102fe4c0877f017d08462748210841f007c4b8898d041e0892117c4e70ed508b62bd84528457007c25389708453007c4b8843504521d6c57289808453007c4b884a70d45089611281bf06760c5c2e684250ed5089627e8715189e08fa111c5ef063d084618c874a835f05dc57840db8bde036a00fc01f1312150c4c04009883a002205fc5451315007e0d7801f08be21ba00fc21113162b04460813512ae045c0828455017e25241b088c1121e020400f8001037e203428440bf817e06be108898a817f1f4c3eb8223087e28ac24e8a2d130212fc25c898d070e17fc1ef85b309ea08941c7822907fe0d6449e895710de1f443ea88c1022e0414000833517f22cd459580bf09e206bc18d84368453255c43783eb0cc6347c4608105166a0ebc5114225887e2fd41fd80471aa5088e21f8a2d0c2a073c0c082178672172a108c5451301083e2ab820b8586237a104c20913a216444ea42098b0e16244e7420793a627642c289d6810b107404241f9801a13720f6c0f705a107ae2b8856b054e16ba0efc503197501fe03f8275154d045605e87ec80c3012c23e811480070bdc17c82a90005015628a8061012e0eac0f2804500a9077665781db8eae1b2c38485d90621072e53783e314d907062a58b7c80ff01fc13a8b5f04f62da20d6c021004a2b7413e837a835322fc4aa810510d9033e067808c82b3056417941a788320f5a0cfc1d1196506762b186b3061d066e29381370a2e27a201bc0370725060e119838282ff20240bd854f0a8a27220bdc809164e27320aec02504ce09b415387f880cf0f4403341518a3a01820a5c163102101ae01f806a827b16743194121857a303a085c5a10565039e1b7848481cb012401f816a81c315ec57140db820a0c7a066c023002e044a065c951020a22ea063c0c715fa052451b40c78276050451340c598ba1412061c5df0bce0bda05dc5750786042c3a7400780b6001a04cc14f0f3502562c089fc812716040408282812309745fb406187a215c202ac0890146034c228826880a717942ee82f4809f1fc40a18151029500261568652800f078c1a6400383da0862000c13d0132000c550800101b22a6c2118c73068e1a7a000c0031542108c3e78057000202d40488a8900062a841568a9303420a9c547807303f22a441558a8d045e014c1428407009e038454d85bf0e861adc38e840304bd000e001852f152e14c4546804f000e028c6118218800f013c001852f152e14c461c8a8c8007001c54d8003152e013c65a8b5a800f0484001c003000e013c030858b1519001e0488a89153e106c54d84f9009e142447b400380062cec00187cf0002035c6b180611519000e3e7800100062a340038a9101ae358a003c04f0006) (q (ReplayFast.packedGroup 6 0x214bc25d0cea175c0bc428d8bc60a3431842658f9e106a115c7670852169c1eb403f899e00fa0adc55702b500fe01f82198aa606b20eec465024d06b62a28982824f07fc0fe802681db02bc05082c8800717742f285e3000603b409680af0376049a09ec0a30166113206ec287176100fe01f80dd01cb28442e640dd807e037401f843f05d6109407289010c3207741ac852d017a2e7c3e785270bc6177411540e5807e039406ec34501ba0ab4194840081cb0bac0d6813d01c907762f585570a8a2334457816111dd0396175803f035a1f3c07285e50bba1464245815703ba17342e3844505ae0bd20eec2eb035a039428c848b0666014a0d6c2eb007e18343e78a2514560a4415c84c5054205142cf823518de100c08a82b705e504f6012813c82b7151446e413d802e08045ce412995de2ed40c78bd2824f146410c805281770ca41fe403f85d600fc05d82c3068a0d4c2e68b43083a32ec06c83fb168a095c28a813708ea2dac17382ed080e1ac2072c527071214a205dc2eb007e02ec09e812702b607740d685e301ca03b424040e585d614642ee85e50bc61f3c094834d01c906b6293852906e602f40898397025a02c40d686b116810776035809918fa32ec52a41ad81622bfc51a415b807e077456e8b09007e077456e82eb017604f4093815b120214a42f285dd091a0c5c04381ac83bb0bac05d813d024e056c29385e50bba14642468087062e24040d6c7bd0359056e0358117009d049e05d8c8081cb0bac5cf87cf045604a205dc0bb01ca0bac01f815b024a0994094829705b205bc0e88b43057e021c1ac8b9f0726049c0ee87ae81770bac01f80e502b604941328129052e0134043852506b2049c23d8c8701750a5e5cf87cf0a4e178c28c830e84cb049419f8297196e045458982650712149a132c7cf0bba146413282ce852f14b42948b9d13f60a5c2f285dd00820b3e246816f03a20cdc5a1415b82ae149c294804d06820bcc19a8333082617320abc5e508a50396175803f0c1a13040728125024e056c043812902ae0d6423c852501770b843e7833b057e0b1c0ee85c50216201c05d41dd8706201c5a080bb8aae151421188fd11e602ec47741578c1a0bac26080e502ae1f220d6c5570a8a108c47588af03ba23ca094c7cf0a5a14a41b981fa81cb039458982cf0bba149c23e804d06820bcc19a833302ce32d42e640e58a5a14a423c85e50bba000a01fc2eb025200fc07283f517421c9c16183450b9a10742218cdf09ca16c40bec5150f6d01ae035870d0a5904f62ab8545108d04a6175803f01ca119c22881290a4a12b438687cf06d20dc40be883505a60d046a28b4b0bbe0bbc17c84db041104a63e782eb08a20da41b8817d0e1a2cb41fa8529027a06b42ee8129091a0c9c238448d85ea122e10c89ad057e171a228c52d0a4e14642288053065202f409643f586da0fd46014467807e039423382ea86830d0410044678f9e119c1b48371165a1c340be82cf0bba14a4100834105e60c9c1948471886e1eba233c52d0a4e2c4c229c5dd059d0bde01381fb053f0da429341598a5a0da409e40e5990200fe30682eb0882130401f82c302b20d1201fc7cf05d600fc1b4837102fa0a7c3e78529027a178c2ee80e4853f00fc14f82d9996a31bc2e6429f8c1a0bac01f83710f9e0da46a284410982045414f8087024e08041a0817d165a0b4c0b782f70bbe0b643d742f9976a2a0c6198c01182a091c36c42d992020d6430689b1098216cc3e7842507e210ec26f80b50e8a209c16c842285ef0cd417a429f82d60a7c0b442cf85f20bdc0dac34116a500fe30682eb088213043e7852d0a4e17942ee803f15b607ec1678125042a1ffc0b682f702d6347c0da843707fd00fe17585270bba17942f187cf007e07ec072c125000500fe175860d08821304296803f0092149c28c87cf01ca05bc093845100a60c9c19b84370b9911464d686610b8d11063e78347973e0db41a385270a320a1a21bc4430876027a211c5570a8a23da20fc4450b990ae6512843f13de0ae220dc39f013e110c2e6440185861f3c2e68345083a100206ec7cf0586171c2e6833b0156107406e81cf013e0aac59142eb8a9e15144bc415982b21734193878b0f9e107404f819f01b20bac12b415985861e2c19d841b09ca0aac0ac441b8f9e1734106833a882b009413341f183e215ba209c16902da00f46314411889232ec06f833a881f059c2fb848488170e145eb8806880f11842f4440597821d5a1fec12705e504661fe81188807049c0ad840286df0dbc240847f06ce0a1a1b7c46300ce0a1c1b784868807071c04f4401888a027a1fecbfd090108ae115848487f311841fc40db88aa036a1fdc2c106750b3e1678ba887f319645fd43e789d217ac3bd83e70e550fae18b819c87cf16f42da8aa287c705f42f441db86322eac273817703b50f860dc8806879b0b1c65043c7875e0cea114c2c10576027a079c0f304510f160d9813083830cdc31a40198382050400c87b507c20f9c50c43af8656001413e43ab8b5618da188c2c7030218da068c0d10119003e007831080f3003c03c430f801e0c3a115c00f04550a1e0078286873f003c51041ad801e06b2085c00f02150e0e0078cf0869b003c1a642cd801e1df2019c00f006500ae007802a83f7003c0fd42a5801e) (ReplayFast.packedGroup 6 0x344505825886430c8442d451b8a3625f22b7c4170acf2b244c74563958a053450b455d923e27444d289d5070e158a190c897022e0a540468321107d0d7630e84e304590c96192898e868f16442bb831a85ef1c9c5d082f683bb00fc0ee402d868e00b2159cb2d07ed07760ee82b2850b14440bc41dd83ba105c13bc5491309077620b851b03ba25f447184cf118624444c9861909d209dc417895b06ae0a144a6873d0aba0d262bb801e84ef129c3938911173e09dc1a4894d06b216042178a6506ba284a1abc4a70b0210bc27e402f98ae159c0178b4c83bb077420b88e3131e133c461896913260d1449f858302ee1912016c4c700590c962be891080cf1d9c00f400f8a2a0db4192868303fe019c0078357050d0ace20b897484ef0db434182770691077620b8ac8805b00b415981dd1805159628a87a48a6b13a429a456384ba302a2afc037165a149a2aec29f028a0b8c23481268a6b13ec21389b6846f14d411d823714cd15660a68a2687c7181c1b9847906d60f8a2a5c0ed0f1514e608585c48a6f1d7431643b78bda0eda29acbdf0482294a11fc0cd047d148e0bb896881b721cc06d88c2895b02941e584ad03e11486137864c8a3b0f240fc451b807e105c51e4513886a02fa287c54d0a0314fc4c144fd8c322e62202c405050512c625884b38bf20e1c2748bf8876f0edc2e985d50966148a1c4c9a9071227120c6c18d19150f3e06f809f087a0b221b3c8b1003d0d5e1b387f9079e0d5a1bdc04106f513e6197832d04fa00ac2ee87aa89ef120c60d44f382ee1a02278c1d30a110cde30a82a4862310fc5168673039e0cdc1884491839e1242277cc070f850cc623082190661016e02d80dc88c70d944a14015802a31d2181c4a505d50ae615c830310510f5623083d480ef0db403b402d88c600b21f3c5fb07cd08462fd821089d70cac4ee43438c860d0a05fc5fb017d03ce07983968817201c08e840a869b0d344fa44e593fe18c202dc05b091e167415f82c70b8a0e0c1978d3689c32034067850888ef03645a143f38b062f2a1a4c3f3070a0a1c26340cb88ee1fbc065432983ee0e5c1f98349065113760e78782899b03c418544b58a5208d402942c5858a2d0a0abc1570a51121e06b806d0bee01a425d8111090d12460ea810a8827033419441b3866a18da0b7c1cd03a212420b5c16f02d606cc09941eb87a21e940f58413095b107415a44a5828a0372249c4ab14f1114e0508af284db114c136449180f6120a246c41d0c6d120e2d485a7013d022e022808a87030c4c07e825b077e10a21a7c381069d11460588186875704dc06e40af815e02c419783aa886f114448d857b123d097e12f8c5485b720ec16d88a0868316743498437068111ee0c28b3088e315c42b585a918a911be11583490851119e55b8b0d0001114e1338c5b0b5218e20dcc189037218d2228c5810afa26aa226c10b0ad9092612485c680af0b8c02b8a4285e32d1417840db894a036a211c38f14e615aa1dec65117d617121dcc38f077a00941dc441f98de100a20dcc6718de107a203c40711ce26d21dbc6f3060a19d438f846e82bb146c0ae83b68827028c05285ae8773146c1dc4407937e20e44de431b8c32338212aca63063630ec1d08c36843f096410f82548807018c5a143fb8c321c8203fca0f028201fa1decc7302aa0e3c05981f087732d1c2b543b7879e15c2118c435133506463cf823103210ec605980a505910e7e1cf890285af17342e3844308760ab416b8a4b013d0eb61d683bd07620edc537439d8f4e1e7c1ce8ab700020ee40c78b0487732c3c1ce8b10876b2e1c1dc8a38875b0fec1d683b514fd10061c7865105f50ff644f84ed114d01de23f807700cd0a9e153826687f730ec1dd8a7086af19441ab41d7814602bc0eb43f5848e08cc5268a5a828729fc0a18a3680cb037c03243dd8fca18d21cfc8f1078623d21c4c42f13550d3e3e2836d172a27a40228089014a034c1ee8c90869b008c0c3409586b20252192c0770f8a0c94087811103f50d2e0b7848302d606cc5ae4341873e172a198c1730bd10a76217894a843f0a7410f430d84960d3a0b9c5e102e50ba61a5830c853f145c14f40f785d203da0bcc61b02f108d614e8234865307dc1ec80b1023a201a0b9c5e702e6136a129cb9304a50c7e0e5850885db04f417641af88ba13b40d741bb901e06ec0b6430f98ee19c217cc1d302dd0bd60e1850085df107418f42ed883a16b2173ca4704ad06465818bf303222e3216cc2cb0dad099613282ff11b9099601f826511d10a5e161825904ae2e9c3fb4265807e151c495420d8a1e21da0c9caff041903760c9815b0a8a22fc14b8545128e153c4bc8b9b0f9e1c9c0338b9f007e24ac16c80dd04c90b662a2890d003e186c2a789790bd625bc2178bff02c2024c1ac81f30a590a5e2a2854f12f200fc495844104c90a3613e8b508433177414641938c1e15140c9815b0bd6007c10c890d12aa208449d857705860d141488583128e0d8414b4265860221b20c9c54502b600fc2f5892b003e086448688bf12aa208449d896f0aee1a441658193068a0c044c381a5128e0b0c2d1886d02420c5c0d5826482e705cc31a42d38fd61ea453583ad14e90b3e12e808115ad0ae6468830110810ade16185cd16862bfc1a2841d01460cc420842a1822e))) (q (ReplayFast.packedGroup 6 0x24c30b8ac1093a014c432409380ce0004439408980ce000443980010efe21d2033c00100ce07b4438854110d9019e00088370a9e066c181886110c621340f9800310be187c03389eb01ba213443185eb0a2a04dc044847080cf0b2c30f85810bd60c646068093034a160c12d8066847f0a54150409580060ae45bb80030572238a044c3bf012900060018089000215144954001811200040acc00312610226000830105fa238c1808001023e26140658003095e0e1c0ac80890ace000c161829712220a443318273129a02045564159898a0a5408b8159166d032e06583011185032e00188b48003000c06588b500062b04065802f0c2e08fc000892b0a8624ba11fc003019624ac2a488d083c3000c4824001822e000c16182970522198c0148001122a245c48c8361070e2cbc33f81a998be1422017c105124500061618291000202044cc8387164a14fc13d8271132e2c64590834503fa00ba065cac10c2e12743bf811f019625744aa88b9070e06a44a884ed14d205dc49a41a99582255408b861700060d440958af90292051c29f8a3316aa14f40f0867f0a59032e08f8ac1022e1dfc00180cb070e06a445f89870e6613b44b1812b07420e6c1d48afd15ee317c50e40cb88aa047c5608617093a184c2f885dd0bbe1dfc24c87010d961be435388c5047e22ec065874710620d64293853c847f136c0b88731116d08ee00182b910e508d61ac8136843f1c2c3668380842f315425241ed840e07b4102821590d6083629f886c81cf184c30b82970bbe130c66f874901cd07b600188730572153c161886b174217342218cdf03d9081e21f8a110521081630986170bba2e8c26141ed80060a5c15c4025996a078a00bc025002e08120f4c5110b2202920f3c7f705560922095c12b15ea136a052c57704ba0b2c05241e38b9a31bc294402380462f241c283d683bb000c10f41798ae605e20e3c4a10f4106d6185816683632d0c06c8296814f139c05383f3063506762578cac8337000c528419189d21e2414141858bc6179407f415980522cb41c98beb004604bc1da41578a9a150c4bc4125824a0ea41d08a44824b2f1c1dd8a408227123450840c385f6007a052c319033901f603e80c313b6044c1ed83d7014a02c429c41138186173406181130b8a19dc1c5411382ae1964330808b024a039409680c300fa171421086770a4e31bc19c80b50586021c0c280fb17c6044a07dc1670eea2104179824702b203ec2a4819082b321dc106887d085e286a0abc0c30a5219dc2e241258f7a201c1c540fb8466091c52c40e581ca030e096841902ae145409b81450d62030c2228b070f2211844038383036203ec28384b9024904660f381ec81eb193c2e340c382ae04dc0a284190d62145403e8b0719761124230880701b2030c0f182cd023203bc07a828f07c62d5a061c00302ae04dc20c8515028a1ac45838461100e03ec22480df01b232ec05d8aff025a135430582e70186185c23e84bd02b1030e40384d5033611f425e87751666030c422419b900e118408c8021030d06464458319114905661228b330eea210a07dc5e903d203ec166415793ea165c1aa412d9a6e2e442108636824b000c30540e183ca099c327878d16f1036e22a84a101c1016602c81e8818713a442540bb814610b2014c395072602940144089847e0e4a03fc41d0b5d01b65bc825280d70084009820480071f3c0014065828e1562029c36115b100fe26782f100c9000e01f84cf0005013e06b85f68007146c0278003042a07740298065057e08d405d83cf03ba13c4001406583a61374055832700fd014e02781dd0006074c0e3404f83ba085428d80031406105c02781d3086e014c032850880a720bc16f80ab05160c5c10385211325013e0ee82150a36000c501861500a6013c08a8159024a055a029c089002601140ac404f83ba146c20b8003042a18542a5804f0a3a027c19380ab096a358c05e8b3f030e136a027c1d3140618542af829f105e0b7c0cd83710bee059c092815908d607ec6a28043055e0ec463682c91706247410385090aba10942e0404385c202aa001c41703ba000c58f8215082e07740018043022e0a5448881cf03aa014c19080cf00020ce412684c500da013c594812d04f602f458e4053822e0a5421f82b5049a1314036838f167a2cdc1d18a2880870c944c9861901b6256a001c1dd0a36000c03580c3058e06d427083330a36105c10a81dd042e010c4038835046a0bca021c911090e0b1c0da80b1072a08ec28485c3173e08d425a83d700a60bcc59f80bd0c9e0bec41a804302260fd40c888ca8477212445988ff11e20e1c0408562842f077410a82bf079e14220dac43f06da0ffc37a8ceb0f89030e26e833b064e071c03fc09f087a1422035c003042a105c28d807f066601ac47181b5166501fe19d80ed067612d411a80bd1595000e19c8335042a146c20b81dd039e15bc0ea806d042e138447189110186000c66882f30cde35042268a0f00fe104c11d824107fa2f7a061c1dd03aa073c2e6843d0a06027c2408be10185085e0ea843f06da0ffc10b8ceb069d15be20b821511c615544c74217887e124410b4351871e0e4c1a884d885670e3c5f582b2842b07742b782c309ba133c1a285cd087a1114085809f16a208540558b228a37105c28d45759a32) (q (ReplayFast.packedGroup 6 0x241c540a380ae02840fc80a30a120d4430a821901a6036401981730a0e133c057812b0816045c02183750bd2135c3ba82db073a14fc41e40af897e0b9c10e8203060608e447140578066039c1e340338a12039c3a985c301be00cc05780570895039e05880e70a1210640fc40e7816207e421081b281cb161c0c840e3884207da06ac399131d01362678004809301343bf8048812b1834015407d886a129c29a404980fa0124438408389e6139c13f407d83da218c03e8869006e085203ec875094e0f7c106886b085e064405f886d0b060c5c2c8807d01850136439854510d901262a1886c80871814262400d869a003201bc043006e081c02284d8808f317c633852c8087276c021404588c20cfa021c207013a02544fa85088083122c20b81e6806f014c103808309760cfc020809d006e14a429380cb191a0ddc3f68167196e0b0c0558043091100fe31a80f70bd100de020809d006e01340224037810612ec1038037173a146402080950236080400d82c3007e0a5a022c0830976081c01b8041173a146428b833f008a1f3c013404585520a5c1004037813a0104023852d009201140268095010600dc25f8041013a0e7406e88c2809b062c0b34047810612fc103804d094a2614023851709762ee401b8519008202740b3818b03ba01942a488b281972dec2944083813a141a020c207013a032c06a85290a5a17942ee80411786020a06ac09d012a31bc2e385cd087a1114001833b000a0a32065c09d083606a429640c98bde0c6a063c01f0b22264a04ec1d300a500ae015823a812b01ec04a843f018e027419c80c7945a025204ec4910b95019603287a6812b051423a80950b8e01ec2e684450216145429380e5160e0f845b74095812a0ccc07240958a2a05143278570811703d43b340898bf20d1a032c387130901860f282691576208a000c13500020252015c1350129000609a8003126200044c985fd127e0c6401582c30b9a0d1402580cb084a160c25b82f5084e18aa015c1350055000609a8001005701844c24001826a012c00087e3000624c41618911091e2d2414b802b078a047c255848f024209ac2638b7080570b0c19d85cd0b8e0cbc156862f01b200aa030c0190602150c4c7404b8032014c0258869060225d202dc6130bba014c00182c3052e17343d580d901ce1122025c0530c2e130c029801910d20bf446c805b0c2617744b786170a7e25b45d1804b0679016e029802d92de150c4b940198032000c029892680330064032802d0afe0782016c05b003200b403080650bda185c24e861900060224274850b118d022600c853f00cb000c494406180320182016c019005a01860ac802f8006153c528402d8efe000c4994019805a016c00180190c26185c2ee849d0096019c017806104e603242934061800600b400c805b0c2e184c2ee804b00ce00bc03283c5018e018429340658c2e184c2ee804b0abe149c03080650249019e30985dd00a6185c3bf80030a52149c2e285cd03c601843e582c30672022c19980bd025e03ea025c05300062bfc293813100c2317c3ba8c7d03bd0066016805b00a6000c04a8019058606c42e6401980b600b404e80530006111c25b802f0032035404480e3167a019c025838d029a028466f8a7e81c705240a38a7f0b6e2f4206ac053026e03540718663098e0eb2071c08918762bac1f28c448113014c263401980a6111c02d80190192022206ac9f1098e0952044c003011103260208cdf01aa032403080e316b204ec58a40e3827e051c57e40c9970e04fc5e8401980a6111c02d809d018e040400c8061029e019a00cc053088e016c09b82d313e2301400c409d80062482033c00317a22cf46678643170e05040a1402f885e08c2016c05b00a6081404a805300ce027417b801300b612dc06581c3005a00ba044c3ab130a150c4d1402f80b6032c0298003022e00bc2648b1703ae0ce46b982e680cf016c0298003040a02541618ba10b9a110c044405b8006016c07180dd110d016e001805310fa038c44384a90a9e21fc2f580c900ce14545d18877085e13f42a9888900b62212071c00301c621fc29f888081c7000c03380e310ee05d45d140e38006185c24e877f1112014c43e84e9019210bc53281910e2e1c542c186eb189e038c441813705f60d641df83e881c7000c51d88808193000c071877f01922222071c0670006221c071854f110621fc28a8ba310ee160442740c98c42019c001805310fa032443f80e3110614545d1887706ae213a071c0030aee213a064c0030afe213a049c5fb09d2115424f86190bde27cc11184fd0e7a0c6c3a581a101921c14204829901c6125a033c00300ce221c2a2888080cf2ba4029c0030002019c02988870efe185c56086131112127443c85df0bba17c4440838701262fe42a184ed110a21ec0cd853f10fd066e26c852707160fc45d782e31469024e1ac83650a4e21fa029c00100a6024c3bf86171582184c24e85df0bba17c40d28893113222342f7845510a207cc0cd8359026e225432f82d50721066e0008387111a2fe4276819b111d07ce29f8890834b000443681ed0a8621c2029c3df00ce0004029885b0efe185c560861310ba127442985df0bba17c442c838706c22fe4276853f10aa215c0cdc38b09b1022666f829680a7022430c85810002) (ReplayFast.packedGroup 6 0x24aa037c06f00e715240398003125501ce17f898480df088425f877f00de0824038c233047a091c1218bd914ba31bc5f7406f8c261774001867d0a51019e2a48962809716740254035996e020a006c0350006003403340358dc6238c371803504ed01b645988cf129a0e7c00f82cf11d900d62a38264801b00a4006806d0efe074400484c100de00d42ee863480df000c08680bd022a05aa01ac52906190036036802908da07340e884610e5218dc071848309b6136401a800d061901b6000804900de0024001833b0efe1304521806c80df000c19d8461001218dc26d8351010a1354036806f01ae09d4207406f82ce11f4169406d89b613540b68d3502d1019e3bf802b00ce092c31b816f01b9019e3bf824b067600ac31a86370bba14a429380cb0c9e02f406e859d168211bc07680c106da04cc3d1403380661bbc13c4023929a230c0408910803301f400c807100da1f6c0ff8067004601d40378073067a03846548ad718ba0eaa038c553004501b6252802280cf008c00180670c1a17ac038807301be1eb43d9861f05961e642be813880cf000c00c80230a9e019c3e340198046006417f879480cf0d1419e802301ba12941d585150f96108c4fb87cd00da0f44033407d8046153c3e3405b893e2832014c0010091008e01187e10c2e12e425f802900021dba014c617097e00a4000875e805300a434486fb0d4e0122014c07100de065c08280488047008c01687e10052016c038804908ba138c645870b0e0606743e6405b805200043b840298f7e185c25e80290e161c0c3dc84e3038e1f32014c0751891008e01187e10f6600a401687e700161e12014c02900b620cc412880500fa000c3fd407d80e201cc1658319062a1b4c29b40678f9a01bc039807d159a2b3c5b0852f15a5016e20b80670c26016c3e683b90bba1e44046806d07a6021a046c21d0fee0b0c16240878f9a01c4037807300fa2ad456680eb16c210442e2407d80de14c42998ae10ad20af2036c07500de343c568406794620b8a02dc0cf01a2021c04640298f6600a43f3841700ea007c3d683190ac21f32014c3490f31008e3bf87e08033000c3d6400180320c04000807d00ce000c14b86130c0a04d402d802904e6007c08f8023130e244c4a0838704ba2db4401806c8047006409a8301000201f4033805b003e032448680230da2024449d402380461c6c24988be8193008c2748019023e04d4180800100fa019c02d801f01a6184c2f88a3b0eb21c0c1c3849a80fb008c27a80190602000409a80c90efe081407480a300fa251c01184f5003213a408e40e980460064180800113061dfc4c8861309d2047c2f88617093a252c1c38a650dfe126a064c1570a0225ea051c543130d019e05180af00320c040008617004613d405180c900ce236a064c0a3017f14fc46e40af91c2150c46e4019826a0062051c13505fa006204dc523127d021e39a833a8037006c5e4408387b21362028c1d309460be426a805080ff13541874051807619c2019c61f0065002e27485fb0c3213d42d9808307be15ec21980a300fe16342c780af045a1d2c39c873d042213fc255831d0d921bbc0e28109088e026c040818f1766021c5c480510d7e352400580e904c20c4a04dc3df07de2bb41d9809b150102be04183df086613d427485b3041501fe2d984e90bf6189427a831b140e281409e807e814716cc312855b0b0e0c6c50382ed1409020e051807d015e2614041812509d217ec30c80bf0bda15e408d831b04221c5c2c389a109260c1c45140bf938e10d425380e4814701f43e68083024a13a42fd80a3136603244e340a38b6613a42fd86250c3217b42bc811b0636084438b84070926024a041c12b017e01f409284e9025e1c5c3ab8493051204ec05189c1136610d4253808281471f342f685790146024c4d7413b827617b42bc80a3113a0c1c4ce413b933e0c1c450412f80fa049430c87090236191c4e040bf817e16cc312837903d504ae03e80af130903262b985870191049605f84e9024a0c64001843500fa129c072819109f6160c38b87090c8e26742b289a0824b129c2894121894e13f2057c619015d02fe21a807d094e02fc18c80031331047601684ab086604742e8857b0baa1d4208ec4ab0f0d006e010801b06de35ea08dc5ed19b5042e0c687d881f7127c20240998132012207bc4350a6903d64708067893a03d427485fb11ba0e1c03384bd0c2623542ee89bb17f1019e07a84170abe302424e8387040a019c27484250322160c3b940f58efe2392073c58107d9015e058805681bf06b44c740d3893a04d400c83010c2e0002059c01b05ad02be25483e6814718740d7408b8b02284a02bc0b305dd012e0458144805b00b4051804b12ea02bc28a8791028a04dc20b87f700ae2d3c161833d04ae036402383f1083d02be4b7853f12d9028e484801f009625d400189270efe25dc4b781e9126d015e46c854912dd012e2a2896e806715f439e4023826a012a006cab90709002604e80e7099e141c2848009143e18c427286370bbe0cbc1d7832d09b2061c08e861501be0364010800d18b61d9c05780230989002628480570c2a086405080d9006605cc28384cf0146002425d80ab0c5e17a42348b5d0369002602b86150066141c00484c5074a0cc2004c057014602840fc86150432)))) (q (q (ReplayFast.packedGroup 6 0x18140bd80090c0a25a43048931118624fc04d82cb043e1bec11a8c8e805718140028985005614fc4be402b8c0a24440068605130a00dc304893101aa007c28880091186026c16c893e804f1814002895a801b00143028985004e037c006853b12f900363028027064a256c22a8985001a20bc015893f0c3e08d433a402b9222037c00f80d50a222d240bc40278c0a256c3048931130a00342f885dd002e25f40258527003e0d6430d851104c60b2c49f40178c0a28f2006c6051361001606e8003005612940138017000a0164015851517460032013c00d005614545d1800d0056145423883cb00f6001419b8027002e00340ae846b01f200ac002851504da1d9c266860d098200a40b78168804f0014015800d0a2a17a416880f106be02f408c8471079601ec30682a50c2a13040cf8028801b00f406e400581ba005c2ef802f000a003401584a50bba11c41c584bb018a11fa006c00d005600bc01880cd172a009a018c02b000a005c018822b01b900c6015825f0949009e0218506801b02740174005805600bc3048017000a00340e781d503a60ce40c4813107560db41b48371022e337c0218ba5004e00c404a81fd04260942018c1cf03961412006c02b0bba149c015802f0c1200140188369006a014c006833b024e0b0415d8c6f0226010404f4035894a00aa018c32d065e0c7a017c02b01ba00bc196862f042e1d9a017c02b01ba005c01a80310056037402585dd005e14ac2388c7b079626e2017c0dd005e00c4015815d00f618242f085df002e0db402280a103a206240988046808b00ac2ee80dd005e0db4018815d00f617842ef80450c6e16a40b780790a1a011e08b80ff024e1292022c0b109ed00c601780dd0bba00ac01e80310a52093c19d403d8056005c01ac4a504be11bc09b4031805e00ac06e804b0c1a100419d82c1057612b422781370f5e0db4260402f805603740a2825f008900ae015860d02fe0b0c125402b8c1a0374247817e802f133c01580dd002e18d4172832f0606080c03583f9075e1fb40c3802f00c6074426d8b5d02cd005e06e80470c6e183401585dd0bbe0b8c18180350012005c0aa8031100e00f2018c06b0406061c01884530676093c27782d2808f03742ee862f0ada057c181403d86fa13042238254806b34dc0af80ac805700ac06e8515028a11c41e881450a2a0e2c238402b806a03cc01580358012001c2208447094a11840238329006a00f41c2816309b227c4169403588c202f401a8451100d011e252813707aa011c252872903fa00f41438396808f19642308a7b1a8a01163b3862f001900f6252847d0a4a0dac39481fd024e11ec06e800308e20a3c01e83d30452095c33f833a8057183400484c6804b009430b80130055004630c8010804b0b0c0124041824606f40778166804b00dc2e385cd004a185c02080d90296011c5a1877f0c26059405485df0bc20bdc059833a80830094393825700820962012c5c7082e1fa430b86130bba149c0128b33005700dc2d980f5005900463958a0c800f012c028836d06d6001c2ee802b00ce0042015c529006e31bc23b81e28023001c2ee852900a20db40258a7700c218141b9808f0022037402740118c120a5a003c04b00a20db41b580670c6a0cbc195803f009a011416385cd01b20a5c0288373000e00dc1b6802b009a00fc31a832b065e011402b81b9165a023c53d8529094a07ec0c283dd002201944614057858e173406c832f065611f41d381bb0131011604f818100ae1712015ca610382171c2e685a50325001e1b5836d0bc6179c308804508ca0ba423c8529009a049c00384eb004a05ac015406783ee27e4199812c80a3019c195805100d214b42d183af0a4e178c06c8519090a0a5c5cb406980ce01442d1804d065e02d42e640678c6a016e2ee852680a3149c2ee8630809f004c036403f865a169431b403d8a2a07f462d832f0ece120c0b7862f00c6059c5b1803e80330064049403b8032335a00dc0190c7d005621a829c8027004c2a485551305004e1108003181201d417e8049002a0bfc0098a3f0442080c5f48183009e0b1c034803d070a1dfc22f802d0a9225e44c3890d12aa0fec02d401580ea0bf40248013044201cc555877f0c26177c2ee85290a4e032c65b82011a8a0ddc0a884d90792165c51a401380ce005430b807d05fe11744618013005a138c03740138442005430b807d05fe004c4ad84a100ce230c001805102021d1c37b87070d92020c4c984ed0136134a009ca0300ce005430b807d05fe0884301845d005a138c253803b037e004c0a9801b13262e2c16e842a8037019c17f88c30442003418b8081127d004e03f80150c2e01f401684a705fe000c1a5816b0042004c00d807700e101fe110801500fa0bfc033802d09c6129c1a1803b8c2e230c00180850076021c03f8168810f00ec088810f00d202840f78128810b185c4618003101e05b40db809b1769020e0068317127e026c5e7407d8aae005430b815880df01f4037899280fb08840ac806700fa0032038c22102b2019c271845d129a10bc041800d132606442688583077e0f0c061406f83b624fa00ac22100de092c1ad84bf0efe0824110800300e2083c33e821b0ffa0cec00a82368107019c17f807d862e01f2040c09b044901f649f82250136230a03ac0030a92) (q (ReplayFast.packedGroup 6 0x2642003c005000e03ec0008617093a160c1b3802305f5001e4bd88bd001624e2002c0010c2e1274001851f0a1e001c00683650052117c01680110c26002420b82c30bbe17c40b18d1902ca0cf41a2833b084a10ec15683171a4a2d44002815d045e0dec23388c480230004014845f005a143c006800706ca005c48984e90021005e2bf855111ca22a400c88d28023000430b849d122624342fd806a801b0004287800d001f00c4016400d8002000c003895d0bda185c24e89070afe0042004c001082e0a5a001c02b000300bc0008077000e000a000c02901060004004800f00fd002600080291406005c03884470106002403b854300a2014c0378575001a048200bc083001200f403f40038006007c288805880032b2406f8001105e001c010807700fe005c06f8057009a001c027882f004200dc5a78515005a012c1df8035102a0174376806306c2039a00bc01f00ea01f414240018026015c02380011362006a000c04701be000402482c301560c5c41780168037037c0008055004e0d94003806d004200cc02683b70cea00e40fa845908b6019c00d86c3007d00ce0108304803317bc30f873d0dfa1a9c108801880470efc573805c803b329c3ce4009803a002427a80610c3e018c02b845500810076030800909ea187c03c800701be018c0258069008a00743438043009a008c3468197006605c41df8064803b001c00484f500e20072034c0070012018c03d80de803b008c00e806880f7129c1ae84e308ba173c40b87190e06329403b4009800e037c016803b0012018c02680610096008c0bb81970d161bb4218808b044e0d641b183bf0786009c00f8429012e0dfc17d40438e7a1bbc0808045090a0d6403883e9077e010a03cc00700dd01ce02e83f680b3007c02c804d009e018403e80a480d70e1c5fc4069888e279a020c057004226c4571403b813a00c401d806b008220bc0408317002d01060278061007620bc00180590632005a01ec003007900d630c87390e0e09bc0534017802e0234047804100d2013c010803480d310e430a806904fa01dc5f58087070e2efa01ac5fb006a1ec2020c08d002e012c011880d0082002401481d301020cbc030807314bd0106046880d0046018c00b842500f6012c010804f0c4602e4347819502e2021403c89ed008102165018084811f1094026804b006e10fc0138063004620341b1808b0de21a3c0cc8195020205c4047806b06ea074c233408f82e201040bb8060811b0274284408783a60124267863700b201dc1e28651023e0e1c5ba403b940600a200bc1bf0a12005c01b80270076008c031807b004210941b180b8802f00ec0118063002e013c03d804d0096008406f86f30dda10c40b08227077e02144f6804500850216031836100ad00ee00b804f037e01ec0108a2d01be1ce4627882d00ed005e01484cf00b2001c06f8009037e0134025802100d2019c501808100ae005c196832f08ae18c4030817705362f3c0d186cf0da21ad4346870f01fa103418f8063004631441e08085032e007c12d82a7020e040c241828103b202dc158803a810b03f41df8457000e314400f842902fd020631a8bc3002d01ee30c861d0012013a01ac04f006a037a039c4cb0311001626d800480cb137c002405d87a20012007c07b001d01560038352807f004c032402180e600fc003804f009a15fc2c0802700c600dc016805d09d2020427d842500420f442b280551922160c1ac840500ad0086003804f0042012a040c007009e01342bf802700ee17e42c08063007e00dc01684e900961c5462786290b061594010405d894e00b201fc05d003d0086002803f01be0184026857f004e00dc010802c80bb15dc026403f8b6601ca017cac901bd00860ed800300b1003601189e6800f000c3bf8007003e00fc00685dd0545003602e802f015a00345c08267017619ca006cd37004200bc151800d0392201a01fc007003e1674041808105461774056856b145e00fc20a81a68103001c00f86930b3a020c01782c3145e00fc1e6843b03e20d0415184f918ba177c00681ab1579001e03b855b0a220164030804d00ea0b2c2bb8007002e0202003c00700fd020e0098046810318c431a858307d500be017803700ff009c29f8076804f009c4be4035804e00d2011c027004501f601380c680f3009c11f4077804e261203ac02716c901ce013832480e3009c1c4406f804e10da036c02705bd01ae013829480d3009c3f14067804e1f72032c0270611018e013894c80c3009c49f4059804e24c202bc02712b5014e01389c480a3009c4ec404f804e264a026c0271221012e01388c2808f009c471404588c20012013c003004d010e26c80048083201c002402f805e31c2004c009000900f601b82b6804f18342a980df05d6037401484a502b600dc14b8027083d00d62c48984800b000c01a89690aa60012013c5151746009a002c035124a259c4b4854f12c200dc016800512d612a4274803d0e3613ec212833d15bd00f6002896b0eb60bfc2f98a0111ad00d630b802f00522aac016803512ce150c4b1403592a200944b089630efe0d94258896a8063185c017c4bf005100ae5558028804f145429481fd068a05f419e4017800a0034004860512d21874015894d004e005c4be803701b6037a015c02b004e003434280050622) (ReplayFast.packedGroup 3 0x1274001800712a625540128959001e257407b800d0059001e003800f8efe0002003c001000a000c0038359002e009445e8979121625fc2fd83870032003c016845f0076045c008400f800211542f78617093a13a424a80890e021c0c00f86f90e121c640078472803300040018617001a002420b82c3098634640b18165077a0d1419d87a7055a349200bc001000e0d640028617093a0034016801712f625e407b897e802f000402d8612801f13ec085842500e5001e0008007001d00460008049004a236c4bc82930566017c1c38a22800f00040028617093a001c0128979096625fa006c0310001001e003800b8146))) (q (ReplayFast.packedGroup 2 0xa422f802d000e000c30b849d09d214d427d801d12a9001e000802908be00b400180050c2e12741ac8007004a1dfc00a8137003e003c1b0895512b214d44ae400f800200b40028617093a252c072894e801b003c009800c801f004c05f88da801b000401280ae800f001400184630645001600080050c2e) (q (ReplayFast.packedGroup 1 0xb0c201800880070004014845f005a001c0018617093a002c4ac89830bfe0e1c5fc84e90efe2642005c0010052117c016842f001e1dfc005400f8002) (ReplayFast.packedGroup 0 0x148005001a0004001894b0a86251a000c00108be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22222 : (runProg 6 (evenMask 217) (s22222,get4 s22222 0) p22222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h26 h28 h36 h43 h46 h52 h64 h94 h96 h100 h107 h111 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s22222 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4368,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z6577,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1977,(R Z7627 u111 111),Z1977,Z1977⟩,(R u57 Z3033 57)⟩,⟨⟨Z267,(R Z4808 u115 115),Z267,Z267⟩,⟨(R Z1100 u30 30),(R Z6875 u111 111),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R (R Z2185 u110 110) u122 122),Z3443⟩,⟨⟨Z440,(R Z5186 u115 115),Z440,Z440⟩,⟨(R u28 Z1404 28),(R Z7050 u111 111),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2480 u46 46) u64 64),Z3718⟩,⟨⟨Z623,(R (R (R Z5408 u26 26) u90 90) u115 115),Z623,Z623⟩,⟨(R u36 Z1766 36),Z7268,(R u36 Z1766 36),(R u36 Z1766 36)⟩,(R u62 Z2792 62),(R (R Z4056 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4648,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z6733,Z970,Z970⟩,⟨(R u71 Z2019 71),(R Z7720 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3188 62)⟩,⟨⟨(R u71 Z320 71),(R Z4889 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z6900,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u43 (R u36 Z2244 36) 43),Z3500⟩,⟨⟨Z514,(R (R Z5316 u26 26) u90 90),Z514,Z514⟩,⟨(R Z1577 u32 32),Z7111,(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u52 Z2576 52),Z3782⟩,⟨⟨(R u7 Z713 7),(R Z5499 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z7337,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2855,(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4752 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z987 28),Z6786,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2071,(R Z7827 u111 111),Z2071,Z2071⟩,Z3321⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4948 u26 26) u78 78) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1225 96),Z6933,(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R (R Z2289 u100 100) u107 107),Z3581⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u1 Z1666 1),Z7173,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2671 52),Z3861⟩,⟨⟨Z769,(R Z5823 u115 115),Z769,Z769⟩,⟨Z1876,Z7455,Z1876,Z1876⟩,(R Z2902 u64 64),(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4785 u26 26) u90 90) u93 93),Z162,Z162⟩,⟨Z1046,Z6818,Z1046,Z1046⟩,(R u121 Z2115 121),Z3378⟩,⟨⟨Z387,(R (R Z5085 u26 26) u90 90),Z387,Z387⟩,⟨(R u28 Z1350 28),Z7021,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R (R Z2347 u111 111) u125 125),Z3620⟩,⟨⟨Z585,(R (R Z5391 u26 26) u90 90),Z585,Z585⟩,⟨(R u36 Z1723 36),Z7204,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2740,(R Z3976 u78 78)⟩,⟨⟨(R u1 Z830 1),Z6031,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,Z7533,Z1925,Z1925⟩,(R u121 Z2957 121),(R (R Z4307 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4524,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,Z6713,Z938,Z938⟩,⟨(R u7 Z1987 7),Z7667,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4812,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1135 7),Z6886,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u43 Z2193 43),Z3454⟩,⟨⟨(R Z461 u26 26),(R (R (R Z5201 u26 26) u86 86) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R u28 (R Z1420 u26 26) 28) u32 32),Z7062,(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R u28 (R Z1420 u26 26) 28) u32 32)⟩,(R (R (R Z2504 u110 110) u111 111) u128 128),Z3735⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5412 u26 26) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u43 Z1776 43),(R Z7284 u111 111),(R u43 Z1776 43),(R u43 Z1776 43)⟩,Z2830,(R Z4064 u78 78)⟩⟩,⟨⟨⟨Z35,Z4672,Z35,Z35⟩,⟨(R u52 Z974 52),Z6744,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2033,Z7776,Z2033,Z2033⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4905 u26 26) u78 78) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z6906,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u43 Z2248 43),Z3506⟩,⟨⟨Z531,(R (R Z5321 u26 26) u90 90),Z531,Z531⟩,⟨(R u96 Z1585 96),Z7124,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3806⟩,⟨⟨(R u7 Z720 7),Z5736,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z7377,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2866,(R Z4252 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4766,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,(R Z6790 u111 111),Z997,Z997⟩,(R Z2078 u100 100),Z3326⟩,⟨⟨(R u7 Z343 7),(R (R Z5031 u78 78) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1231 u86 86),Z6942,(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R Z2294 u100 100),Z3589⟩,⟨⟨(R u28 Z560 28),(R (R Z5369 u26 26) u90 90),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1692 65),Z7177,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 (R u36 Z2676 36) 52),Z3874⟩,⟨⟨Z780,(R Z5854 u115 115),Z780,Z780⟩,⟨Z1899,Z7474,Z1899,Z1899⟩,(R (R Z2927 u116 116) u118 118),(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4792 u26 26) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1072 u86 86),Z6850,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u121 Z2128 121),Z3386⟩,⟨⟨(R u1 Z401 1),(R Z5097 u115 115),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1379,Z7026,Z1379,Z1379⟩,(R u43 Z2407 43),Z3670⟩,⟨⟨(R Z595 u92 92),(R (R Z5395 u26 26) u90 90),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1744,Z7227,Z1744,Z1744⟩,Z2761,Z3992⟩,⟨⟨(R u65 Z847 65),Z6245,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1945 u46 46),Z7569,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z6719,Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z7675 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z302 7),Z4853,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),Z6890,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2200 43),Z3469⟩,⟨⟨Z481,(R (R (R Z5206 u26 26) u86 86) u90 90),Z481,Z481⟩,⟨(R Z1470 u30 30),Z7075,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u57 Z2518 57),Z3754⟩,⟨⟨Z657,(R (R Z5416 u26 26) u90 90),Z657,Z657⟩,⟨(R (R Z1814 u100 100) u115 115),Z7300,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z2836,(R Z4120 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4720,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z978 28),Z6756,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z2042 36),Z7786,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z4917 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1186,Z6912,Z1186,Z1186⟩,(R u36 Z2253 36),Z3522⟩,⟨⟨(R Z544 u107 107),(R (R Z5325 u26 26) u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1605 u93 93),Z7146,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u52 Z2620 52),Z3824⟩,⟨⟨(R u71 Z733 71),Z5772,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z7385 u111 111),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R Z2877 u115 115),(R (R (R Z4258 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4773 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1017 u92 92),Z6800,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R Z2082 u100 100),Z3352⟩,⟨⟨(R u71 Z363 71),(R (R Z5073 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6965,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R Z2316 u46 46),Z3595⟩,⟨⟨(R u28 Z566 28),(R (R Z5374 u26 26) u90 90),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1700 65),(R Z7185 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 (R u36 Z2682 36) 52),Z3879⟩,⟨⟨(R u96 Z801 96),(R Z5866 u115 115),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1905,Z7479,Z1905,Z1905⟩,(R u57 Z2936 57),(R (R Z4297 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4796 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z6859,Z1079,Z1079⟩,(R Z2157 u46 46),Z3413⟩,⟨⟨(R u65 Z421 65),Z5146,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,Z7037,Z1387,Z1387⟩,(R u43 Z2418 43),Z3679⟩,⟨⟨Z599,(R (R Z5399 u26 26) u90 90),Z599,Z599⟩,⟨Z1757,Z7234,Z1757,Z1757⟩,(R (R Z2770 u118 118) u125 125),Z4019⟩,⟨⟨(R u65 Z856 65),Z6325,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z7599,Z1951,Z1951⟩,Z3018,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4636,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u115 115),Z6725,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u71 Z2007 71),Z7706,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z314 7),Z4858,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z6895,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u43 Z2213 43),Z3473⟩,⟨⟨(R Z490 u90 90),(R (R Z5217 u86 86) u115 115),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1566,Z7088,Z1566,Z1566⟩,(R u121 Z2542 121),Z3760⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5459 u115 115),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u36 Z1819 36),Z7320,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2850,(R (R (R Z4191 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4736 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z983 52),Z6760,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2058,Z7803,Z2058,Z2058⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4942 u26 26) u78 78) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u32 32),Z6925,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2280,Z3546⟩,⟨⟨Z548,(R (R (R Z5334 u26 26) u90 90) u93 93),Z548,Z548⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z7155 u111 111),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2633,Z3833⟩,⟨⟨(R u71 Z745 71),(R Z5782 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1836 36),Z7417,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u52 Z2885 52),(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4779 u86 86) u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6809,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u57 Z2091 57),Z3372⟩,⟨⟨(R u71 Z367 71),(R (R Z5081 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1344 28),Z6986,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3609⟩,⟨⟨Z577,(R (R Z5379 u26 26) u90 90),Z577,Z577⟩,⟨Z1712,Z7197,Z1712,Z1712⟩,(R u52 Z2688 52),Z3883⟩,⟨⟨Z811,Z5872,Z811,Z811⟩,⟨Z1920,(R Z7498 u111 111),Z1920,Z1920⟩,(R u57 Z2947 57),(R (R Z4302 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4803,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1086,(R Z6866 u111 111),Z1086,Z1086⟩,Z2164,Z3425⟩,⟨⟨(R u65 Z428 65),(R Z5178 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),Z7046,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2463,Z3708⟩,⟨⟨Z611,(R (R (R Z5403 u26 26) u90 90) u115 115),Z611,Z611⟩,⟨(R Z1761 u100 100),(R Z7262 u111 111),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u62 Z2783 62),Z4038⟩,⟨⟨Z887,Z6469,Z887,Z887⟩,⟨(R Z1973 u118 118),(R Z7615 u111 111),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3029 57),Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4402 u93 93) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z912 u86 86) u90 90),Z6579,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u7 Z1981 7),Z7637,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨Z268,Z4809,Z268,Z268⟩,⟨(R Z1101 u30 30),(R Z6878 u111 111),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2186 u122 122),Z3445⟩,⟨⟨Z447,Z5188,Z447,Z447⟩,⟨(R u28 Z1414 28),Z7055,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2498,Z3719⟩,⟨⟨Z625,(R (R (R Z5409 u26 26) u90 90) u115 115),Z625,Z625⟩,⟨(R u36 Z1768 36),(R Z7275 u111 111),(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2825,(R (R (R Z4058 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4654 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z6741,Z971,Z971⟩,⟨(R u71 Z2022 71),Z7722,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4894 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z6901,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2245 43),Z3501⟩,⟨⟨Z520,(R (R Z5317 u26 26) u90 90),Z520,Z520⟩,⟨(R Z1578 u32 32),Z7112,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2585,Z3800⟩,⟨⟨(R u7 Z714 7),Z5506,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1825 36),(R Z7340 u111 111),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2859,(R (R Z4236 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u52 (R u28 Z988 28) 52),Z6787,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z2072,(R Z7831 u111 111),Z2072,Z2072⟩,Z3322⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4950 u26 26) u78 78) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1226 96),Z6938,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R (R Z2290 u100 100) u107 107),Z3582⟩,⟨⟨(R u28 Z556 28),(R (R Z5363 u26 26) u90 90),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1672 1),Z7174,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 (R u36 Z2672 36) 52),Z3866⟩,⟨⟨Z771,(R Z5831 u115 115),Z771,Z771⟩,⟨Z1879,Z7462,Z1879,Z1879⟩,Z2914,(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨Z184,(R (R Z4788 u26 26) u90 90),Z184,Z184⟩,⟨Z1047,Z6823,Z1047,Z1047⟩,(R u121 Z2117 121),Z3382⟩,⟨⟨(R u1 Z389 1),(R (R Z5086 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1351 28),Z7022,(R u28 Z1351 28),(R u28 Z1351 28)⟩,(R u43 Z2402 43),Z3627⟩,⟨⟨Z587,(R (R (R Z5392 u26 26) u90 90) u115 115),Z587,Z587⟩,⟨(R u36 Z1724 36),Z7209,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2741,(R Z3984 u86 86)⟩,⟨⟨(R u65 Z840 65),Z6077,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z7540,Z1928,Z1928⟩,(R u121 Z2961 121),(R (R Z4308 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4532,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,Z6715,Z940,Z940⟩,⟨(R u7 Z1990 7),Z7672,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3069 u107 107) u115 115)⟩,⟨⟨(R Z295 u78 78),(R (R Z4821 u93 93) u115 115),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1137 7),Z6887,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u43 Z2194 43),Z3455⟩,⟨⟨Z462,(R (R (R Z5202 u26 26) u86 86) u90 90),Z462,Z462⟩,⟨Z1461,Z7064,Z1461,Z1461⟩,Z2507,Z3737⟩,⟨⟨(R Z651 u93 93),(R (R Z5413 u26 26) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1777,(R Z7287 u111 111),Z1777,Z1777⟩,Z2831,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z975 28),Z6748,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z2036 36),Z7782,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z326 71),(R Z4906 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z6909,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u43 Z2249 43),Z3517⟩,⟨⟨Z540,(R (R (R Z5322 u26 26) u90 90) u115 115),Z540,Z540⟩,⟨(R u96 Z1586 96),Z7138,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R (R Z2611 u118 118) u122 122),Z3818⟩,⟨⟨(R u7 Z722 7),Z5750,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1829 36),(R Z7380 u111 111),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2874 u115 115),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,Z6793,Z999,Z999⟩,(R Z2079 u100 100),Z3328⟩,⟨⟨(R u7 Z344 7),(R Z5052 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),Z6953,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2295,Z3591⟩,⟨⟨(R u28 Z562 28),(R (R Z5370 u26 26) u90 90),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1694 65),Z7180,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2677 52),Z3875⟩,⟨⟨(R Z783 u32 32),(R Z5855 u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1900,Z7475,Z1900,Z1900⟩,(R (R Z2928 u118 118) u128 128),(R (R (R Z4294 u26 26) u90 90) u115 115)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4793 u26 26) u90 90),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1073 u86 86) u93 93),Z6856,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R Z2131 u107 107),Z3388⟩,⟨⟨(R u1 Z405 1),(R (R Z5110 u93 93) u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1384,Z7027,Z1384,Z1384⟩,(R u43 Z2412 43),Z3672⟩,⟨⟨(R Z596 u92 92),(R (R Z5396 u26 26) u90 90),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1746,Z7229,Z1746,Z1746⟩,(R (R Z2766 u118 118) u125 125),(R Z3994 u93 93)⟩,⟨⟨(R u65 Z849 65),Z6269,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1948 u46 46),Z7572,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 (R u57 Z2966 57) 62),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4576,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z944,Z6720,Z944,Z944⟩,⟨(R u7 Z1996 7),Z7677,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z304 7),(R Z4854 u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z6892,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2207 43),Z3470⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5207 u26 26) u86 86) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),Z7076,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u57 Z2521 57),Z3756⟩,⟨⟨Z663,(R (R Z5417 u26 26) u90 90),Z663,Z663⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7301,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,Z2839,(R (R Z4126 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4727,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 (R u28 Z979 28) 52),Z6757,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z2044,(R Z7791 u111 111),Z2044,Z2044⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z4919 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u32 32),Z6917,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2254,Z3524⟩,⟨⟨(R Z545 u107 107),(R (R Z5326 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z7152,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R u52 Z2623 52),Z3825⟩,⟨⟨(R u71 Z736 71),(R Z5774 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1833 36),(R Z7389 u111 111),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2878,(R (R (R Z4259 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4774 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z6803 u111 111),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z2083,Z3353⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5074 u26 26) u90 90) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z6970,Z1341,Z1341⟩,(R Z2318 u46 46),Z3596⟩,⟨⟨Z573,(R (R Z5376 u26 26) u90 90),Z573,Z573⟩,⟨(R u65 Z1701 65),Z7190,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 (R u36 Z2683 36) 52),Z3880⟩,⟨⟨(R u96 Z803 96),(R Z5868 u115 115),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1911,(R Z7483 u111 111),Z1911,Z1911⟩,(R u57 Z2942 57),(R (R Z4298 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4797 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1080,Z6863,Z1080,Z1080⟩,(R Z2159 u46 46),Z3415⟩,⟨⟨(R u65 Z422 65),(R Z5167 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),Z7038,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2425,Z3682⟩,⟨⟨Z602,(R (R Z5400 u26 26) u90 90),Z602,Z602⟩,⟨Z1758,Z7242,Z1758,Z1758⟩,(R u62 Z2774 62),Z4020⟩,⟨⟨Z864,Z6327,Z864,Z864⟩,⟨Z1957,(R Z7602 u111 111),Z1957,Z1957⟩,(R u57 Z3019 57),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4640,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u115 115),Z6726,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u71 Z2010 71),Z7712,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z317 7),Z4866,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z6896,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u43 Z2214 43),Z3489⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5266 u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1568,Z7089,Z1568,Z1568⟩,(R u121 Z2550 121),Z3762⟩,⟨⟨Z705,Z5461,Z705,Z705⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7326,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2851,(R (R (R Z4192 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4745 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z984 28),(R Z6761 u111 111),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2059,Z7808,Z2059,Z2059⟩,Z3317⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4944 u26 26) u78 78) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1213 96),Z6926,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2281,Z3547⟩,⟨⟨(R u28 Z549 28),(R (R (R (R Z5335 u26 26) u90 90) u93 93) u115 115),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z7158,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R u52 Z2667 52),Z3839⟩,⟨⟨(R u71 Z748 71),Z5783,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z7428,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2888,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4782 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z6812,Z1023,Z1023⟩,(R u57 Z2093 57),Z3373⟩,⟨⟨(R u71 Z368 71),(R (R Z5082 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1346 28),Z7003,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3610⟩,⟨⟨Z579,(R (R Z5380 u26 26) u90 90),Z579,Z579⟩,⟨(R u36 Z1715 36),Z7198,(R u36 Z1715 36),(R u36 Z1715 36)⟩,Z2719,Z3885⟩,⟨⟨(R u1 Z814 1),Z6005,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1922,Z7506,Z1922,Z1922⟩,(R u57 Z2948 57),(R (R Z4303 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z6869,Z1088,Z1088⟩,Z2171,Z3427⟩,⟨⟨(R u65 Z430 65),Z5181,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u92 92),Z7047,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2475 u46 46) u64 64),Z3710⟩,⟨⟨Z615,(R (R Z5405 u26 26) u90 90),Z615,Z615⟩,⟨(R Z1762 u100 100),Z7264,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u62 Z2786 62),Z4042⟩,⟨⟨(R Z888 u26 26),Z6471,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7618,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 (R u43 Z3030 43) 57),Z4359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4411 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z6677 u111 111),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1984 7),Z7654,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3045 121)⟩,⟨⟨Z269,Z4810,Z269,Z269⟩,⟨Z1129,Z6884,Z1129,Z1129⟩,(R (R Z2187 u110 110) u122 122),Z3446⟩,⟨⟨Z453,(R (R (R Z5193 u26 26) u86 86) u90 90),Z453,Z453⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),Z7060,(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,(R (R (R Z2501 u110 110) u111 111) u128 128),Z3722⟩,⟨⟨Z638,(R (R (R Z5410 u26 26) u90 90) u115 115),Z638,Z638⟩,⟨(R u36 Z1771 36),Z7278,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2826,(R (R (R Z4059 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4663,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z972 28),Z6742,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2030,(R Z7727 u111 111),Z2030,Z2030⟩,Z3211⟩,⟨⟨(R u71 Z322 71),(R Z4897 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z6903,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 Z2246 43),Z3503⟩,⟨⟨Z522,(R (R Z5319 u26 26) u90 90),Z522,Z522⟩,⟨Z1579,Z7121,Z1579,Z1579⟩,Z2596,Z3801⟩,⟨⟨(R u7 Z716 7),(R Z5584 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z7347,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,Z2860,(R Z4240 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z989 52),Z6788,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2076,Z7833,Z2076,Z2076⟩,Z3323⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4951 u26 26) u78 78) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1227,Z6939,Z1227,Z1227⟩,(R (R Z2292 u100 100) u107 107),Z3583⟩,⟨⟨Z557,(R (R Z5367 u26 26) u90 90),Z557,Z557⟩,⟨Z1680,Z7175,Z1680,Z1680⟩,(R u52 (R u36 Z2674 36) 52),Z3868⟩,⟨⟨Z773,Z5850,Z773,Z773⟩,⟨Z1895,Z7468,Z1895,Z1895⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨Z188,(R (R Z4789 u26 26) u90 90),Z188,Z188⟩,⟨Z1049,Z6833,Z1049,Z1049⟩,(R u121 Z2119 121),Z3384⟩,⟨⟨(R u1 Z392 1),(R (R Z5087 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z7023,Z1358,Z1358⟩,Z2403,Z3663⟩,⟨⟨Z590,(R (R Z5393 u26 26) u90 90),Z590,Z590⟩,⟨(R u36 Z1726 36),Z7221,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2757,(R (R Z3986 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6079,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z7546,Z1931,Z1931⟩,(R u121 Z2962 121),(R (R Z4310 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4540,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z6716,Z941,Z941⟩,⟨(R u7 Z1992 7),Z7673,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4849,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),Z6888,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2196 43),Z3456⟩,⟨⟨(R Z464 u26 26),(R (R (R (R Z5203 u26 26) u86 86) u90 90) u115 115),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1464,Z7069,Z1464,Z1464⟩,(R u57 Z2509 57),Z3738⟩,⟨⟨Z653,(R (R Z5414 u26 26) u90 90),Z653,Z653⟩,⟨(R u43 Z1782 43),Z7294,(R u43 Z1782 43),(R u43 Z1782 43)⟩,Z2833,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4706 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,Z6749,Z976,Z976⟩,⟨Z2038,Z7783,Z2038,Z2038⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z327 71),(R (R Z4907 u78 78) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z6910,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u43 (R u36 Z2250 36) 43),Z3519⟩,⟨⟨(R Z541 u107 107),(R (R Z5323 u26 26) u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u96 Z1588 96),Z7139,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3822⟩,⟨⟨(R u7 Z723 7),Z5761,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z7383,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2875,(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4768 u26 26) u86 86) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,Z6794,Z1002,Z1002⟩,Z2080,Z3335⟩,⟨⟨(R u71 Z361 71),(R (R Z5068 u86 86) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z6959,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2310,Z3593⟩,⟨⟨(R u28 Z563 28),(R (R Z5371 u26 26) u90 90),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1695 65),Z7182,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 (R u36 Z2678 36) 52),Z3877⟩,⟨⟨(R u96 Z790 96),Z5860,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1902,(R Z7476 u111 111),Z1902,Z1902⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z4295 u26 26) u90 90) u115 115)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R (R Z4794 u26 26) u90 90) u115 115),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R Z1074 u86 86) u93 93),Z6857,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,Z2136,Z3390⟩,⟨⟨(R u65 Z415 65),(R Z5113 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R Z7028 u111 111),Z1385,Z1385⟩,(R u43 Z2413 43),Z3675⟩,⟨⟨(R Z597 u92 92),(R (R Z5397 u26 26) u90 90),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1755,Z7231,Z1755,Z1755⟩,(R (R Z2767 u118 118) u125 125),Z4008⟩,⟨⟨(R u65 Z851 65),Z6271,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1949 u46 46),Z7582,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 (R u57 Z2970 57) 62),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4624,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,Z6723,Z948,Z948⟩,⟨(R u7 Z1997 7),(R Z7682 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z305 7),Z4855,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z6893,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2210 43),Z3471⟩,⟨⟨(R Z488 u78 78),(R Z5211 u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1473,Z7077,Z1473,Z1473⟩,(R u121 Z2538 121),Z3758⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5427 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z7303,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,Z2842,(R (R Z4127 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4730,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z980 52),Z6758,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u36 Z2047 36),Z7798,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1204 u32 32),Z6919,(R Z1204 u32 32),(R Z1204 u32 32)⟩,(R u36 Z2259 36),Z3531⟩,⟨⟨Z546,(R (R (R Z5330 u26 26) u90 90) u93 93),Z546,Z546⟩,⟨(R u96 (R u94 Z1635 94) 96),Z7153,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2629,Z3829⟩,⟨⟨(R u71 Z739 71),(R Z5779 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z7392 u111 111),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u52 Z2879 52),(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4776 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6806,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u57 (R u43 Z2086 43) 57),Z3355⟩,⟨⟨(R u71 Z365 71),(R (R Z5078 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1342 28),Z6975,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R Z2320 u46 46),Z3606⟩,⟨⟨Z574,(R (R (R Z5377 u26 26) u90 90) u115 115),Z574,Z574⟩,⟨(R u65 Z1704 65),Z7195,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 (R u36 Z2685 36) 52),Z3881⟩,⟨⟨(R u96 Z804 96),Z5869,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1914,Z7490,Z1914,Z1914⟩,(R u57 Z2943 57),(R (R Z4299 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4798 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z6864,Z1082,Z1082⟩,(R Z2161 u46 46),Z3422⟩,⟨⟨(R u65 Z424 65),Z5170,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),Z7041,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2454,Z3696⟩,⟨⟨Z605,(R (R Z5401 u26 26) u90 90),Z605,Z605⟩,⟨(R Z1759 u100 100),Z7258,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u62 Z2780 62),Z4022⟩,⟨⟨Z871,Z6425,Z871,Z871⟩,⟨Z1963,Z7604,Z1963,Z1963⟩,(R u57 (R u43 Z3021 43) 57),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u115 115),Z6731,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u71 Z2013 71),Z7718,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z318 71),(R Z4878 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z6897,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2242,Z3491⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5308 u86 86),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1569,Z7091,Z1569,Z1569⟩,(R u121 Z2551 121),Z3763⟩,⟨⟨(R u7 Z707 7),(R Z5483 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1822 36),(R Z7329 u111 111),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2853,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4746 u78 78) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 (R u28 Z985 28) 52),Z6764,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z2064,Z7818,Z2064,Z2064⟩,Z3318⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1215,Z6928,Z1215,Z1215⟩,Z2284,Z3548⟩,⟨⟨Z551,(R (R (R Z5336 u26 26) u90 90) u93 93),Z551,Z551⟩,⟨Z1659,Z7163,Z1659,Z1659⟩,(R u52 Z2668 52),Z3840⟩,⟨⟨(R Z754 u111 111),Z5785,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z7438,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u52 Z2890 52),(R (R Z4282 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4783 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z6815 u111 111),Z1032,Z1032⟩,(R u57 (R u43 Z2095 43) 57),Z3375⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5083 u26 26) u90 90) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1347 28),Z7010,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3611⟩,⟨⟨Z581,(R (R Z5381 u26 26) u90 90),Z581,Z581⟩,⟨Z1717,(R Z7199 u111 111),Z1717,Z1717⟩,Z2729,Z3886⟩,⟨⟨(R u1 Z817 1),Z6007,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,Z7516,Z1923,Z1923⟩,(R u121 Z2955 121),(R (R Z4305 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4806,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1092,(R Z6871 u111 111),Z1092,Z1092⟩,Z2177,Z3428⟩,⟨⟨(R u65 Z431 65),(R Z5183 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1402 28),Z7048,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R (R Z2477 u46 46) u64 64),Z3713⟩,⟨⟨Z620,(R (R Z5406 u26 26) u90 90),Z620,Z620⟩,⟨Z1763,Z7266,Z1763,Z1763⟩,(R u62 Z2787 62),Z4046⟩,⟨⟨Z894,Z6509,Z894,Z894⟩,⟨(R (R Z1975 u110 110) u118 118),Z7619,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z3031 57),Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4516,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z6705 u111 111),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1986 7),Z7661,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z270,Z4811,Z270,Z270⟩,⟨(R u7 Z1132 7),Z6885,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2188 u110 110) u122 122),Z3447⟩,⟨⟨Z458,(R (R (R Z5198 u26 26) u86 86) u90 90),Z458,Z458⟩,⟨(R (R u28 Z1419 28) u32 32),Z7061,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),Z3733⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5411 u26 26) u90 90) u115 115),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z7283,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,Z2827,(R (R (R Z4060 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z6743,Z973,Z973⟩,⟨Z2032,Z7770,Z2032,Z2032⟩,Z3231⟩,⟨⟨(R u71 Z324 71),Z4903,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z6905,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 (R u36 Z2247 36) 43),Z3505⟩,⟨⟨Z525,(R (R Z5320 u26 26) u90 90),Z525,Z525⟩,⟨(R u96 Z1584 96),Z7122,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3803⟩,⟨⟨(R u7 Z719 7),(R Z5586 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1827 36),Z7364,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2865,(R Z4244 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4763 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 (R u28 Z990 28) 52),Z6789,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R Z2077 u100 100),(R Z7834 u111 111),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3325⟩,⟨⟨(R u7 Z342 7),(R (R Z4961 u78 78) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1228 96),Z6940,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R Z2293 u100 100) u107 107),Z3585⟩,⟨⟨(R u28 Z558 28),(R (R (R Z5368 u26 26) u90 90) u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1689 65),Z7176,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2675 52),Z3873⟩,⟨⟨(R Z779 u32 32),(R Z5853 u115 115),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1897,Z7469,Z1897,Z1897⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4791 u26 26) u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z6836 u111 111),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R u121 Z2126 121),Z3385⟩,⟨⟨(R u1 Z398 1),(R Z5088 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R Z7024 u111 111),Z1378,Z1378⟩,Z2404,Z3666⟩,⟨⟨(R Z593 u92 92),(R (R Z5394 u26 26) u90 90),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1743,(R Z7224 u111 111),Z1743,Z1743⟩,Z2758,Z3990⟩,⟨⟨(R u65 Z845 65),Z6081,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z7552,Z1937,Z1937⟩,(R u121 Z2963 121),(R (R Z4311 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4560,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,Z6717,Z942,Z942⟩,⟨(R u7 Z1993 7),Z7674,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4851,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1141 7),Z6889,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2198 43),Z3458⟩,⟨⟨Z470,(R (R (R Z5204 u26 26) u86 86) u90 90),Z470,Z470⟩,⟨(R Z1469 u30 30),Z7074,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2512 57),Z3739⟩,⟨⟨Z654,(R (R Z5415 u26 26) u90 90),Z654,Z654⟩,⟨(R (R Z1813 u100 100) u107 107),Z7299,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2834,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z977 52),Z6752,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u36 Z2041 36),(R Z7784 u111 111),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3255⟩,⟨⟨(R u71 Z330 71),(R (R Z4916 u78 78) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z6911,Z1182,Z1182⟩,(R u43 (R u36 Z2251 36) 43),Z3521⟩,⟨⟨(R Z543 u107 107),(R (R Z5324 u26 26) u90 90),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u96 Z1589 96),Z7145,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R u52 Z2619 52),Z3823⟩,⟨⟨(R u7 Z725 7),(R Z5763 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1831 36),Z7384,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2876 u115 115),(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4769 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1008,Z6795,Z1008,Z1008⟩,(R Z2081 u100 100),Z3351⟩,⟨⟨(R u71 Z362 71),(R Z5071 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z6964,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2313,Z3594⟩,⟨⟨(R u28 Z565 28),(R (R Z5372 u26 26) u90 90),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1698 65),Z7183,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 (R u36 Z2680 36) 52),Z3878⟩,⟨⟨(R u96 Z794 96),(R Z5864 u115 115),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1903,Z7478,Z1903,Z1903⟩,(R u57 Z2933 57),(R (R (R Z4296 u26 26) u90 90) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4795 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z6858,Z1077,Z1077⟩,Z2145,Z3412⟩,⟨⟨(R u65 Z418 65),(R Z5143 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z7031 u111 111),Z1386,Z1386⟩,Z2415,Z3677⟩,⟨⟨(R Z598 u92 92),(R (R (R Z5398 u26 26) u90 90) u115 115),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1756,Z7232,Z1756,Z1756⟩,(R (R Z2769 u118 118) u125 125),Z4011⟩,⟨⟨(R u65 Z853 65),(R Z6281 u111 111),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1950 u46 46),(R Z7585 u111 111),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u62 (R u57 Z2971 57) 62),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4628,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,Z6724,Z964,Z964⟩,⟨Z1998,Z7699,Z1998,Z1998⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z306 7),Z4857,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z6894,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u43 Z2212 43),Z3472⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5212 u86 86),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1553,Z7078,Z1553,Z1553⟩,(R u121 Z2541 121),Z3759⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5458,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1817 u107 107) u115 115),Z7314,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z2848,Z4179⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4735 u26 26) u78 78) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z981 28),Z6759,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2054,Z7799,Z2054,Z2054⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z334,(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),Z334,Z334⟩,⟨Z1205,Z6924,Z1205,Z1205⟩,(R u36 Z2260 36),Z3545⟩,⟨⟨Z547,(R (R (R Z5333 u26 26) u90 90) u93 93),Z547,Z547⟩,⟨(R u96 Z1640 96),Z7154,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2632,Z3830⟩,⟨⟨(R u71 Z742 71),(R Z5780 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z7405,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u52 Z2884 52),(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4778 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6807,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u57 Z2089 57),Z3357⟩,⟨⟨(R u71 Z366 71),(R (R Z5080 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1343 28),Z6976,(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2339,Z3608⟩,⟨⟨Z576,(R (R Z5378 u26 26) u90 90),Z576,Z576⟩,⟨Z1706,Z7196,Z1706,Z1706⟩,(R u52 (R u36 Z2686 36) 52),Z3882⟩,⟨⟨(R Z806 u78 78),Z5871,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1919,Z7495,Z1919,Z1919⟩,(R u57 Z2945 57),(R (R Z4300 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4802,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1083,Z6865,Z1083,Z1083⟩,(R Z2162 u46 46),Z3424⟩,⟨⟨(R u65 Z427 65),(R Z5173 u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),Z7045,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2461,Z3707⟩,⟨⟨Z609,(R (R Z5402 u26 26) u90 90),Z609,Z609⟩,⟨(R Z1760 u100 100),Z7259,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u62 Z2781 62),(R Z4030 u115 115)⟩,⟨⟨(R Z885 u26 26),Z6427,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7606,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3022 57),(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4646,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u115 115),Z6732,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2016 71),Z7719,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z319 71),Z4881,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z6898 u111 111),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u43 Z2243 43),Z3498⟩,⟨⟨(R u43 Z503 43),(R Z5310 u86 86),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1574 u32 32),Z7101,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2560,Z3780⟩,⟨⟨(R u7 Z710 7),(R Z5494 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1823 36),Z7334,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2854,(R Z4216 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4749 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z986 52),Z6773,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2070,Z7823,Z2070,Z2070⟩,Z3319⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4947 u26 26) u78 78) u90 90) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1217 96),(R Z6929 u111 111),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2287,Z3550⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1663 1),(R Z7167 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 (R u36 Z2669 36) 52),Z3854⟩,⟨⟨Z758,Z5787,Z758,Z758⟩,⟨Z1871,Z7454,Z1871,Z1871⟩,(R u52 Z2897 52),(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4784 u26 26) u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1044,Z6817,Z1044,Z1044⟩,(R u57 Z2100 57),Z3376⟩,⟨⟨(R u71 Z370 71),(R (R Z5084 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1349 28),Z7016,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2346 u110 110) u125 125),Z3613⟩,⟨⟨Z583,(R (R Z5390 u26 26) u90 90),Z583,Z583⟩,⟨Z1720,Z7203,Z1720,Z1720⟩,Z2735,(R Z3975 u78 78)⟩,⟨⟨(R u1 Z823 1),Z6029,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R Z7519 u111 111),Z1924,Z1924⟩,(R u121 Z2956 121),(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z4807,Z247,Z247⟩,⟨(R Z1098 u30 30),Z6874,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R Z2183 u110 110) u122 122),Z3441⟩,⟨⟨Z436,(R Z5185 u115 115),Z436,Z436⟩,⟨(R u28 Z1403 28),Z7049,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R Z2478 u46 46) u64 64),Z3716⟩,⟨⟨Z621,(R (R Z5407 u26 26) u90 90),Z621,Z621⟩,⟨(R Z1764 u100 100),Z7267,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u62 Z2790 62),(R Z4052 u78 78)⟩,⟨⟨Z906,Z6511,Z906,Z906⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7620 u111 111),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 (R u43 Z3032 43) 57),Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22222 ok22222)
