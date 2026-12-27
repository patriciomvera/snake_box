import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s22503 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 8486322014807327686684) (lf 286727) (lf 286727)) (node (lf 169328347742228) (lf 963882476215304250) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321375) (lf 130853024677926) (lf 15101321375) (lf 15101321375)) (lf 3162443)) (node (node (lf 29139004465171) (lf 8264952087519248678956) (lf 29139004465171) (lf 29139004465171)) (node (lf 13624729795) (lf 963882476215304264) (lf 13624729795) (lf 13624729795)) (lf 1621361843598295112) (lf 810733698323546123)) (node (node (lf 10625756950164884652048) (lf 1026915280154820652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436448781) (lf 8412724221582542372950) (lf 5436448781) (lf 5436448781)) (lf 8121147495) (lf 1035927976698888203)) (node (node (lf 3288703019) (lf 1008905279691817012) (lf 3288703019) (lf 3288703019)) (node (lf 14698569875) (lf 9395503116) (lf 14698569875) (lf 14698569875)) (lf 3195163) (lf 1026938369496236039))) (node (node (node (lf 188423) (lf 8265006121918684200988) (lf 188423) (lf 188423)) (node (lf 34638576050203) (lf 1026940568519524410) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321425) (lf 114362765934666) (lf 15101321425) (lf 15101321425)) (lf 3490133)) (node (node (lf 50031738707987) (lf 9150404810258172526636) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 119853881704520) (lf 117111747289283) (lf 117111747289283)) (lf 58830516477995) (lf 1035913683047514123)) (node (node (lf 15235113123) (lf 864790088797077556) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1117015860944126048) (lf 6376005711) (lf 6376005711)) (lf 206716307161192) (lf 7114014731)) (node (node (lf 846773498580074636) (lf 954863182198407222) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967038151) (lf 765696601867108372) (lf 14967038151) (lf 14967038151)) (lf 3227941) (lf 1117015860944044043))) (node (node (node (lf 81000834017446539126980612) (lf 8412634117704157593628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35738356211759) (lf 1026926274868215872) (lf 35738356211759) (lf 35738356211759)) (lf 6778806309) (lf 3440993)) (node (node (lf 18143888187405) (lf 8486367059599694495788) (lf 18143888187405) (lf 18143888187405)) (node (lf 117661570228418) (lf 9150548943038434689100) (lf 117661570228418) (lf 117661570228418)) (lf 1958063) (lf 1026915279751708683)) (node (node (lf 12148121765) (lf 8265006135112823734324) (lf 12148121765) (lf 12148121765)) (node (lf 14966972615) (lf 16443031590) (lf 14966972615) (lf 14966972615)) (lf 3162371) (lf 116553870278663)) (node (node (lf 12819226795) (lf 8043744286519220420662) (lf 12819226795) (lf 12819226795)) (node (lf 1558295504352788506) (lf 792726996127137814) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391797) (lf 6715389547731715719196))) (node (node (node (lf 2214731789) (lf 9150566931048665137180) (lf 2214731789) (lf 2214731789)) (node (lf 1441187619047604256) (lf 8412679173491640680512) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 108203214782563847118798886) (lf 3424627)) (node (node (lf 4228128799) (lf 8265096202707324796972) (lf 4228128799) (lf 4228128799)) (node (lf 99740291179273090748661770) (lf 8486484175180238897236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023669) (lf 954862082686615563)) (node (node (lf 1450149) (lf 918833287144243252) (lf 1450149) (lf 1450149)) (node (lf 15101206733) (lf 1103509465208782916) (lf 15101206733) (lf 15101206733)) (lf 3211535) (lf 1117004865827602443)) (node (node (lf 3691421747) (lf 1035927976967716918) (lf 3691421747) (lf 3691421747)) (node (lf 14832803997) (lf 13288128544) (lf 14832803997) (lf 14832803997)) (lf 3440961) (lf 7896017197248293535772)))) (node (node (node (node (lf 1335435) (lf 918820090991296540) (lf 1335435) (lf 1335435)) (node (lf 134153036538020) (lf 1035940071326974010) (lf 134153036538020) (lf 134153036538020)) (node (lf 14967070879) (lf 111062083518506) (lf 14967070879) (lf 14967070879)) (lf 3359055)) (node (node (lf 46731190509573) (lf 9150395803058917769260) (lf 46731190509573) (lf 46731190509573)) (node (lf 15235375299) (lf 1035940071326974024) (lf 15235375299) (lf 15235375299)) (lf 1908967) (lf 85771235573788)) (node (node (lf 2617548835) (lf 1116987273641803820) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849485) (lf 9150611998930776129622) (lf 121509793849485) (lf 121509793849485)) (lf 7986798647) (lf 1116992772475125814)) (node (node (lf 3288703013) (lf 9150611980239078457396) (lf 3288703013) (lf 3288703013)) (node (lf 186922681647124) (lf 7231871351402665394188) (lf 186922681647124) (lf 186922681647124)) (lf 3375389) (lf 117657073172566))) (node (node (node (lf 106507) (lf 9150449837458353291292) (lf 106507) (lf 106507)) (node (lf 1414162721943142426) (lf 1035951066443415610) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 8191246189211708604484) (lf 6913040483) (lf 6913040483)) (lf 3490135)) (node (node (lf 120407194837147) (lf 981879282807029804) (lf 120407194837147) (lf 120407194837147)) (node (lf 116561924366530) (lf 125351439925320) (lf 116561924366530) (lf 116561924366530)) (lf 876589) (lf 810742500255236140)) (node (node (lf 55528894275619) (lf 963869282075623476) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731147) (lf 1117019159479009382) (lf 7449731147) (lf 7449731147)) (lf 2007261) (lf 918839882200645643)) (node (node (lf 4228259887) (lf 7896125297933001785398) (lf 4228259887) (lf 4228259887)) (node (lf 1761493) (lf 262164) (lf 1761493) (lf 1761493)) (lf 3211559) (lf 125351439925255))) (node (node (node (lf 112161729912970) (lf 8043735265026314502172) (lf 112161729912970) (lf 112161729912970)) (node (lf 106115691372719) (lf 8043699256020504772672) (lf 106115691372719) (lf 106115691372719)) (lf 13134550210374361710628) (lf 3391845)) (node (node (lf 1279039888305586188) (lf 963864884029227052) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1035945575865442498) (lf 8486511192379956658252) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 15638077617) (lf 94565113888775)) (node (node (lf 1026919682631049378) (lf 9150449850652492824628) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 53331750412365) (lf 16443064362) (lf 53331750412365) (lf 53331750412365)) (lf 3260675) (lf 119856096297032)) (node (node (lf 1450033) (lf 963870382929657910) (lf 1450033) (lf 1450033)) (node (lf 999920078253867162) (lf 909811792090497050) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359031) (lf 7822194192156302082076))) (node (node (node (lf 5436088337) (lf 9150593952646429409308) (lf 5436088337) (lf 5436088337)) (node (lf 12953567420) (lf 8265123235300205346880) (lf 12953567420) (lf 12953567420)) (lf 135805324288199) (lf 3408249)) (node (node (lf 6375596055) (lf 9150539918246993887276) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 8486511196778003169364) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023651) (lf 1008905281906409524)) (node (node (lf 1400875) (lf 8412670159695316156468) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 765688905285664780) (lf 6107603027) (lf 6107603027)) (lf 3326223) (lf 981901276328181844)) (node (node (lf 3959873587) (lf 981890277923356730) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034767) (lf 93469494558756) (lf 53332690034767) (lf 53332690034767)) (lf 3178821) (lf 8486313007608072929308)))) (node (node (node (node (lf 1597603) (lf 1026906483658801180) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503578646) (lf 1008922871206674490) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 111062486171696) (lf 1843297) (lf 1843297)) (lf 3260753)) (node (node (lf 10182981046450943836164) (lf 7527091331768779194412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042021443) (lf 1008922871206674504) (lf 55531042021443) (lf 55531042021443)) (lf 16712016101) (lf 954848888546885643)) (node (node (lf 3422871587) (lf 7527091336166825705524) (lf 3422871587) (lf 3422871587)) (node (lf 121509793800333) (lf 1008926170412744794) (lf 121509793800333) (lf 121509793800333)) (lf 16712130743) (lf 112155286781963)) (node (node (lf 95119232770189) (lf 918834384642457654) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 96766418878476) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3522845) (lf 1026940568519524363))) (node (node (node (lf 1155211) (lf 1008892084880998428) (lf 1155211) (lf 1155211)) (node (lf 12685058221) (lf 125351439925306) (lf 12685058221) (lf 12685058221)) (lf 15504023779) (lf 3473755)) (node (node (lf 8043492070650799079562) (lf 94565114003500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630279) (lf 8265096220299510841420) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 94567328710700)) (node (node (lf 10773132750418740527108) (lf 1035926877187293236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 100949364644900102929465414) (lf 1103509461450686476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577847519) (lf 954868683447631936)) (node (node (lf 7449468971) (lf 918834386655871030) (lf 7449468971) (lf 7449468971)) (node (lf 2040021) (lf 11811553300) (lf 2040021) (lf 2040021)) (lf 3195179) (lf 1117018061242564708))) (node (node (node (lf 81605370723245044590002182) (lf 954848890023739420) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953575583) (lf 918839884214009920) (lf 12953575583) (lf 12953575583)) (lf 1099004218327990436) (lf 3228009)) (node (node (lf 120956816408716) (lf 1116987273641525292) (lf 120956816408716) (lf 120956816408716)) (node (lf 57729796874309) (lf 9150611993433217990732) (lf 57729796874309) (lf 57729796874309)) (lf 15570960560) (lf 1116987274916986924)) (node (node (lf 12282290339) (lf 1026919677798449204) (lf 12282290339) (lf 12282290339)) (node (lf 12396644407632502292552) (lf 16443277380) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3547567) (lf 9329000520)) (node (node (lf 11879702701) (lf 981884781439172662) (lf 11879702701) (lf 11879702701)) (node (lf 15101305051) (lf 7453250302382673575962) (lf 15101305051) (lf 15101305051)) (lf 3440955) (lf 774704904928591900))) (node (node (node (lf 1812111379) (lf 1035913683316555804) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 1008911876761583680) (lf 1597507) (lf 1597507)) (lf 8781695141208057757862) (lf 3506553)) (node (node (lf 14966841503) (lf 8265123224305089069100) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 1026937270387376212) (lf 44535388921925) (lf 44535388921925)) (lf 1859763) (lf 1035926877187244043)) (node (node (lf 90068884478223274941366282) (lf 8412679166894570913844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 738667307118805004) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3277077) (lf 1026937272601968724)) (node (node (lf 12148170915) (lf 1116998268757737530) (lf 12148170915) (lf 12148170915)) (node (lf 105784551419033653416149022) (lf 96768163708966) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439) (lf 7084369465202851627036)))) (node (node (node (node (lf 4630618117) (lf 7527136358968959959068) (lf 4630618117) (lf 4630618117)) (node (lf 135252682399922) (lf 1117009263874179130) (lf 135252682399922) (lf 135252682399922)) (node (lf 1585320401457250336) (lf 108864402407486) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375445)) (node (node (lf 10256777044238822162438) (lf 8264961094718503436332) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55531042086981) (lf 1117009263874179144) (lf 55531042086981) (lf 55531042086981)) (lf 7181459531) (lf 981870490002604060)) (node (node (lf 11476983971) (lf 8264961099116549947444) (lf 11476983971) (lf 11476983971)) (node (lf 990904631520952460) (lf 1117012562409242714) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577781943) (lf 123154631229498)) (node (node (lf 846773498580123812) (lf 100062672142390) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641372183) (lf 127552744914956) (lf 52232641372183) (lf 52232641372183)) (lf 3277089) (lf 119856096428122))) (node (node (node (lf 1155085) (lf 1116978477548503068) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 918839882200711232) (lf 1564735) (lf 1564735)) (lf 1035953273856082082) (lf 3277151)) (node (node (lf 1286173) (lf 7822284272944942678060) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 9150539935839179931724) (lf 56630687948871) (lf 56630687948871)) (lf 1648378493358686254) (lf 963864887586111532)) (node (node (lf 12148056227) (lf 7527136372163099492404) (lf 12148056227) (lf 12148056227)) (node (lf 16040730831) (lf 2007072) (lf 16040730831) (lf 16040730831)) (lf 16510730462) (lf 105562445267008)) (node (node (lf 11879702699) (lf 8412670160794827784246) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 262166) (lf 52232909840411) (lf 52232909840411)) (lf 3260721) (lf 1117019160754192486))) (node (node (node (lf 1433759) (lf 8265123215508996046876) (lf 1433759) (lf 1433759)) (node (lf 1581121) (lf 8412670166292385923136) (lf 1581121) (lf 1581121)) (lf 61029942616103) (lf 3309935)) (node (node (lf 120958896808076) (lf 8412634126500250615852) (lf 120958896808076) (lf 120958896808076)) (node (lf 58829979623499) (lf 963886875604074580) (lf 58829979623499) (lf 58829979623499)) (lf 811091) (lf 864790088797028363)) (node (node (lf 11879637157) (lf 7896125296833490157620) (lf 11879637157) (lf 11879637157)) (node (lf 12396644407632502259728) (lf 16443490398) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3244301) (lf 1035940071326973963)) (node (node (lf 12953460909) (lf 9150593966940080570422) (lf 12953460909) (lf 12953460909)) (node (lf 15101305045) (lf 11140382752) (lf 15101305045) (lf 15101305045)) (lf 3277119) (lf 7084360458003596869660))) (node (node (node (lf 5570256915) (lf 7084360466799689891884) (lf 5570256915) (lf 5570256915)) (node (lf 13356277955) (lf 9150611986836148224064) (lf 13356277955) (lf 13356277955)) (lf 66527500755045) (lf 3416479)) (node (node (lf 53328528777233) (lf 8412724198492798189612) (lf 53328528777233) (lf 53328528777233)) (node (lf 42336231399437) (lf 8265123247394833252438) (lf 42336231399437) (lf 42336231399437)) (lf 2007269) (lf 954863182198259719)) (node (node (lf 95668988559498) (lf 981883681927544884) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (lf 3277079) (lf 1117009263874179083)) (node (node (lf 819754100241744018) (lf 125351037042746) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101321435) (lf 111061815083046) (lf 15101321435) (lf 15101321435)) (lf 3293511) (lf 7896026204447548293148))))) (node (node (node (node (node (lf 548883) (lf 819740901202378780) (lf 548883) (lf 548883)) (node (lf 1098981675319574692) (lf 981896874993221690) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967070935) (lf 8191237165519779430438) (lf 14967070935) (lf 14967070935)) (lf 3195211)) (node (node (lf 46731190509587) (lf 8412526040109193527340) (lf 46731190509587) (lf 46731190509587)) (node (lf 14161600707) (lf 981896874993221704) (lf 14161600707) (lf 14161600707)) (lf 15638257893) (lf 810733704162213916)) (node (node (lf 87046201075363972919820304) (lf 9150611975841031946284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912724082885) (lf 1008923971389489238) (lf 114912724082885) (lf 114912724082885)) (lf 8121147479) (lf 100062672109575)) (node (node (lf 24741897609229) (lf 9150593965840568942644) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 882782497342226444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244315) (lf 1026938369496236043))) (node (node (node (lf 319495) (lf 8412580074508629049372) (lf 319495) (lf 319495)) (node (lf 1414164371814629418) (lf 119853881704506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305041) (lf 127556905664586) (lf 15101305041) (lf 15101305041)) (lf 3539285)) (node (node (lf 85231410240267290920763402) (lf 864785690750566444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 1117012562409111624) (lf 125907840311491) (lf 125907840311491)) (lf 13355938164155175485482) (lf 1035913685531148316)) (node (node (lf 8338730055520019054755) (lf 98960878813236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 1035953265735155812) (lf 7449747535) (lf 7449747535)) (lf 25233924214) (lf 9329000506)) (node (node (lf 1433647) (lf 1026920777310076982) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 10334978068) (lf 16577650887) (lf 16577650887)) (lf 3260709) (lf 1035953265466703879))) (node (node (node (lf 112711552966797) (lf 8486421093999130017820) (lf 112711552966797) (lf 112711552966797)) (node (lf 35738356211743) (lf 105560230395968) (lf 35738356211743) (lf 35738356211743)) (lf 7047258149) (lf 3490145)) (node (node (lf 1279039888305635348) (lf 864785693569187884) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 126457663250626) (lf 8265123241897275113548) (lf 126457663250626) (lf 126457663250626)) (lf 16040927441) (lf 1026915282369413164)) (node (node (lf 15369347237) (lf 8412580087702768582708) (lf 15369347237) (lf 15369347237)) (node (lf 16040714439) (lf 1103489671985922086) (lf 16040714439) (lf 16040714439)) (lf 3187075) (lf 116553870278667)) (node (node (lf 16040452267) (lf 8265105215404137693238) (lf 16040452267) (lf 16040452267)) (node (lf 12765570287405265141786) (lf 15570108438) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424565) (lf 7084324429206577840156))) (node (node (node (lf 3288473613) (lf 8412724189696705167388) (lf 3288473613) (lf 3288473613)) (node (lf 175926222913568) (lf 8486466149786613104704) (lf 175926222913568) (lf 175926222913568)) (lf 108203214755541699262988326) (lf 3506547)) (node (node (lf 6375612447) (lf 8412670155297269645356) (lf 6375612447) (lf 6375612447)) (node (lf 120410416455883) (lf 981901274113589332) (lf 120410416455883) (lf 120410416455883)) (lf 2007267) (lf 963869282075574283)) (node (node (lf 1908901) (lf 9150503893848021368884) (lf 1908901) (lf 1908901)) (node (lf 123159329751244) (lf 1103496271203270726) (lf 123159329751244) (lf 123159329751244)) (lf 3244303) (lf 1117004867103031372)) (node (node (lf 3959857203) (lf 1116992771199942710) (lf 3959857203) (lf 3959857203)) (node (lf 14832738461) (lf 15570108448) (lf 14832738461) (lf 14832738461)) (lf 3506497) (lf 8043591149838238384156)))) (node (node (node (node (lf 1597579) (lf 954848888547131420) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 112157300195386) (lf 1499191) (lf 1499191)) (node (lf 14967038159) (lf 127554758180906) (lf 14967038159) (lf 14967038159)) (lf 3178833)) (node (node (lf 46732801187861) (lf 819749694074175532) (lf 46732801187861) (lf 46732801187861)) (node (lf 8338874188302428700867) (lf 112157300195400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16712016103) (lf 864776894657298443)) (node (node (lf 2885984291) (lf 819754092120686644) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301381) (lf 1117010363385987158) (lf 121510062301381) (lf 121510062301381)) (lf 7986667575) (lf 105557411708939)) (node (node (lf 3020201997) (lf 1035926877456089140) (lf 3020201997) (lf 3020201997)) (node (lf 1531270608053633044) (lf 93467883945996) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3391773) (lf 1117010363385823243))) (node (node (node (lf 221195) (lf 918820090991411228) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 123152416636986) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 8781650085962545086532) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 120407060603027) (lf 1008900880973905964) (lf 120407060603027) (lf 120407060603027)) (node (lf 125358017388738) (lf 1117018059967332424) (lf 125358017388738) (lf 125358017388738)) (lf 827469) (lf 819749693805658123)) (node (node (lf 29140078338053) (lf 981883680853540916) (lf 29140078338053) (lf 29140078338053)) (node (lf 6375989319) (lf 16442818572) (lf 6375989319) (lf 6375989319)) (lf 2007229) (lf 918839886428602432)) (node (node (lf 7449485359) (lf 8043699250522946633782) (lf 7449485359) (lf 7449485359)) (node (lf 1843415) (lf 111055640723476) (lf 1843415) (lf 1843415)) (lf 3260711) (lf 125353654567012))) (node (node (node (lf 918828892453707914) (lf 8265096193911231774748) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106115691372703) (lf 8265060184905422045248) (lf 106115691372703) (lf 106115691372703)) (lf 125909316706469) (lf 3359079)) (node (node (lf 103914386186381) (lf 981879282807144492) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453701) (lf 1008918473831350348) (lf 44535120453701) (lf 44535120453701)) (lf 15973810384) (lf 94565113888779)) (node (node (lf 1368103) (lf 918833285130944564) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 16443113520) (lf 53331750412361) (lf 53331750412361)) (lf 3318163) (lf 123154631229512)) (node (node (lf 11215908654132681342992) (lf 8265123229802647207990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 999920078253801626) (lf 90170288537626) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522871) (lf 8043555121041219354652))) (node (node (node (lf 5436219409) (lf 8486529180390187106332) (lf 5436219409) (lf 5436219409)) (node (lf 106115624304816) (lf 8412697187890150195264) (lf 106115624304816) (lf 106115624304816)) (lf 131407143526599) (lf 3424633)) (node (node (lf 6375858207) (lf 8412679162496524402732) (lf 6375858207) (lf 6375858207)) (node (lf 981897982156300426) (lf 1008922871877861460) (lf 981897982156300426) (lf 981897982156300426)) (lf 2023635) (lf 1026919677798285319)) (node (node (lf 58827831877675) (lf 954862084163272756) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 9395404812) (lf 6107619411) (lf 6107619411)) (lf 3178773) (lf 1008922871206674439)) (node (node (lf 3691405347) (lf 1008911876090232890) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034719) (lf 7231889378995314442276) (lf 53332690034719) (lf 53332690034719)) (lf 3195205) (lf 810733701947621404)))) (node (node (node (node (lf 106663500726410) (lf 1035913683047759900) (lf 106663500726410) (lf 106663500726410)) (node (lf 11437512780695877238806) (lf 1026937269984591930) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332689952801) (lf 127555160834096) (lf 53332689952801) (lf 53332689952801)) (lf 3293521)) (node (node (lf 10182981059645553156114) (lf 7822239236948668891180) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 46734412161093) (lf 1026937269984591944) (lf 46734412161093) (lf 46734412161093)) (lf 2040041) (lf 954848892238331932)) (node (node (lf 11476967587) (lf 7822239241346715402292) (lf 11476967587) (lf 11476967587)) (node (lf 990906280989769924) (lf 9150593986731289870426) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023655) (lf 116553870163979)) (node (node (lf 103915460059277) (lf 954863182198292534) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (lf 3178785) (lf 1026940571136852058))) (node (node (node (lf 1269899) (lf 1026906483658915868) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 1117018059967332410) (lf 12685058205) (lf 12685058205)) (lf 15369789635) (lf 3490139)) (node (node (lf 981871590655615114) (lf 1116987273641410604) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 43435608825923) (lf 8412670172889455689804) (lf 43435608825923) (lf 43435608825923)) (lf 61030076833871) (lf 918828891312324652)) (node (node (lf 10773348923200854310916) (lf 98963160514612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027448523) (lf 2007060) (lf 14027448523) (lf 14027448523)) (lf 16577847487) (lf 963875882702389312)) (node (node (lf 4228243495) (lf 7896161326730020814902) (lf 4228243495) (lf 4228243495)) (node (lf 2040033) (lf 15570108436) (lf 2040033) (lf 2040033)) (lf 3244331) (lf 126450951569419))) (node (node (node (lf 1302667) (lf 8043744272225569259548) (lf 1302667) (lf 1302667)) (node (lf 12819292335) (lf 7896161332227578953792) (lf 12819292335) (lf 12819292335)) (lf 1099005867796758692) (lf 3391851)) (node (node (lf 120958896808090) (lf 7822338316140471222316) (lf 120958896808090) (lf 120958896808090)) (node (lf 12101532530700077023300) (lf 1035940071595622476) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 974947) (lf 819754091852234759)) (node (node (lf 12282355879) (lf 1035926877187407924) (lf 12282355879) (lf 12282355879)) (node (lf 101553310987325458780586000) (lf 16443293766) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3383707) (lf 954875276826345483)) (node (node (lf 11879702701) (lf 9150566945342316298294) (lf 11879702701) (lf 11879702701)) (node (lf 14832853205) (lf 96767358402586) (lf 14832853205) (lf 14832853205)) (lf 3506491) (lf 9150359765465805717532))) (node (node (node (lf 5570207763) (lf 1116978477548781596) (lf 5570207763) (lf 5570207763)) (node (lf 4765294659) (lf 9150593972437638709312) (lf 4765294659) (lf 4765294659)) (lf 9076843046387410583718) (lf 3539321)) (node (node (lf 53328528793629) (lf 8412697176895033917484) (lf 53328528793629) (lf 53328528793629)) (node (lf 5436448843) (lf 9150611997831264501844) (lf 5436448843) (lf 5436448843)) (lf 1728691) (lf 98965375500340)) (node (node (lf 783720904639398026) (lf 963869283418030132) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 765688905285681164) (lf 14430150867) (lf 14430150867)) (lf 3162391) (lf 1035944469373550603)) (node (node (lf 12148170899) (lf 112155286896698) (lf 12148170899) (lf 12148170899)) (node (lf 12913153249393488019486) (lf 104464745218086) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211591) (lf 819740898920677404)))) (node (node (node (node (lf 2483200005) (lf 7822284264148849655836) (lf 2483200005) (lf 2483200005)) (node (lf 135252212596902) (lf 1008923970718318650) (lf 135252212596902) (lf 135252212596902)) (node (lf 1585320401457250336) (lf 127556503011396) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391829)) (node (node (lf 1269787) (lf 8412535047308448284716) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 1026938369496236104) (lf 55531042021381) (lf 55531042021381)) (lf 7181459499) (lf 1026906483658555399)) (node (node (lf 12013854883) (lf 8412535051706494795828) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989720716) (lf 8486529217773582450784) (lf 990906280989720716) (lf 990906280989720716)) (lf 16577650871) (lf 125351036928011)) (node (node (lf 792728653582860428) (lf 7822284278442500816950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672326) (lf 7305793435686459179020) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326241) (lf 1117012562409111563))) (node (node (node (lf 42334217805837) (lf 7896125283639350624284) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356244535) (lf 954868679756546112) (lf 35738356244535) (lf 35738356244535)) (lf 1876069) (lf 3318163)) (node (node (lf 18143888236565) (lf 7896071249239915102252) (lf 18143888236565) (lf 18143888236565)) (node (lf 98530627489893313900199942) (lf 8265105227498765598796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958119) (lf 981879286095626284)) (node (node (lf 15369281699) (lf 7822284277342989189172) (lf 15369281699) (lf 15369281699)) (node (lf 13893198023) (lf 134703328296992) (lf 13893198023) (lf 13893198023)) (lf 16510730430) (lf 1116998268757737479)) (node (node (lf 12819243183) (lf 8486457137089800208438) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275530) (lf 765702099425329174) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309873) (lf 136347495776267))) (node (node (node (lf 1695903) (lf 8412697168098940895260) (lf 1695903) (lf 1695903)) (node (lf 35738356162593) (lf 8486457142587358347328) (lf 35738356162593) (lf 35738356162593)) (lf 57731273252903) (lf 3482023)) (node (node (lf 1302559) (lf 8486421102795223040044) (lf 1302559) (lf 1302559)) (node (lf 50033081278531) (lf 9150548947436481200212) (lf 50033081278531) (lf 50033081278531)) (lf 811059) (lf 864790093830291508)) (node (node (lf 1368229) (lf 8265060178308352278580) (lf 1368229) (lf 1368229)) (node (lf 123709085573325) (lf 16443572328) (lf 123709085573325) (lf 123709085573325)) (lf 3260685) (lf 112157300195335)) (node (node (lf 1450157) (lf 8486529194683838267446) (lf 1450157) (lf 1450157)) (node (lf 15101305037) (lf 11408850976) (lf 15101305037) (lf 15101305037)) (lf 3350935) (lf 810733699665920028))) (node (node (node (lf 12013756563) (lf 810742495758942252) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 1035933474525855808) (lf 13624713411) (lf 13624713411)) (lf 57731273498697) (lf 3383707)) (node (node (lf 53330676293661) (lf 8486511174787770613804) (lf 53330676293661) (lf 53330676293661)) (node (lf 5167996941) (lf 8412697199984778100822) (lf 5167996941) (lf 5167996941)) (lf 2007253) (lf 954863182198259723)) (node (node (lf 1417261) (lf 9150566944242804670516) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 84671790792716) (lf 14698602707) (lf 14698602707)) (lf 3293463) (lf 981902372551442443)) (node (node (lf 169328347856932) (lf 7114129466) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025195679) (lf 114360350015526) (lf 123710025195679) (lf 123710025195679)) (lf 3342663) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657544220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134153036538034) (lf 1008918473160097850) (lf 134153036538034) (lf 134153036538034)) (node (lf 122610245099679) (lf 96768432144426) (lf 122610245099679) (lf 122610245099679)) (lf 3260747)) (node (node (lf 46732801122323) (lf 8486313016404165951532) (lf 46732801122323) (lf 46732801122323)) (node (lf 15235342531) (lf 1008918473160097864) (lf 15235342531) (lf 15235342531)) (lf 136904835916005) (lf 819740897712504843)) (node (node (lf 10625756967207516225552) (lf 1035922479409578028) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114912724082829) (lf 8486529212276024311894) (lf 114912724082829) (lf 114912724082829)) (lf 8121147447) (lf 100062672109579)) (node (node (lf 3020251173) (lf 8486529193584326639668) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 909804095509102604) (lf 1744981) (lf 1744981)) (lf 3277083) (lf 1026938372113596502))) (node (node (node (lf 581639) (lf 8486367050803601473564) (lf 581639) (lf 581639)) (node (lf 1414164371814629402) (lf 1117012562409111610) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709958095056) (lf 130857453863016) (lf 123709958095056) (lf 123709958095056)) (lf 3359063)) (node (node (lf 85232590831888008332066826) (lf 918828887084318764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 1026943867054456904) (lf 125908377182403) (lf 125908377182403)) (lf 876645) (lf 85771235967004)) (node (node (lf 1351717) (lf 918833285130829876) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 9150621013826612281444) (lf 5302214727) (lf 5302214727)) (lf 25233924200) (lf 136347495383051)) (node (node (lf 3288719403) (lf 100062672257078) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553951430) (lf 909811792090447892) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309861) (lf 1035953265466703883))) (node (node (node (lf 94568470126730) (lf 918820093004709916) (lf 94568470126730) (lf 94568470126730)) (node (lf 11732417495893667069982) (lf 7822338327135587500096) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 57731139018789) (lf 3514795)) (node (node (lf 1279039888305635340) (lf 918828887084433452) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 126458200121538) (lf 981896876067078220) (lf 126458200121538) (lf 126458200121538)) (lf 16040927409) (lf 1035922479140667403)) (node (node (lf 15369412773) (lf 8486367063997741006900) (lf 15369412773) (lf 15369412773)) (node (lf 16040845519) (lf 1103490771497566246) (lf 16040845519) (lf 16040845519)) (lf 3195139) (lf 116557561364552)) (node (node (lf 12819226791) (lf 8412679167994082541622) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 765696601867157530) (lf 122610245001371) (lf 122610245001371)) (lf 3506485) (lf 774704902646890524))) (node (node (node (lf 5435957261) (lf 8486511165991677591580) (lf 5435957261) (lf 5435957261)) (node (lf 106115691421873) (lf 963875880487796800) (lf 106115691421873) (lf 106115691421873)) (lf 128108608643271) (lf 3252619)) (node (node (lf 2080595991) (lf 8486457131592242069548) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 9150566961834990714964) (lf 120410282221763) (lf 120410282221763)) (lf 2007251) (lf 981883680853491723)) (node (node (lf 1908913) (lf 8043735278220454035508) (lf 1908913) (lf 1908913)) (node (lf 1728595) (lf 1103509465343000646) (lf 1728595) (lf 1728595)) (lf 3260687) (lf 963886874261880843)) (node (node (lf 3557187619) (lf 954868679756480570) (lf 3557187619) (lf 3557187619)) (node (lf 1826911) (lf 1044942872669356064) (lf 1826911) (lf 1826911)) (lf 3522881) (lf 8264952078723155656732)))) (node (node (node (node (lf 1335443) (lf 981870486714007580) (lf 1335443) (lf 1335443)) (node (lf 30239992635415) (lf 1117004865827602490) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038111) (lf 8560199070791429079082) (lf 14967038111) (lf 14967038111)) (lf 3211601)) (node (node (lf 46732801122309) (lf 7084369473998944649260) (lf 46732801122309) (lf 46732801122309)) (node (lf 1613893) (lf 1117004865827602504) (lf 1613893) (lf 1613893)) (lf 16712016101) (lf 85771235688476)) (node (node (lf 6644080675) (lf 7084369478396991160372) (lf 6644080675) (lf 6644080675)) (node (lf 114912724033677) (lf 8412724223781565628506) (lf 114912724033677) (lf 114912724033677)) (lf 2040055) (lf 4832313355)) (node (node (lf 97318390292621) (lf 9150620987438333214772) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681532436) (lf 7453250294686092181516) (lf 186922681532436) (lf 186922681532436)) (lf 3440925) (lf 1008926169741606923))) (node (node (node (lf 352267) (lf 954848888547246108) (lf 352267) (lf 352267)) (node (lf 12953559213) (lf 1117015860944044090) (lf 12953559213) (lf 12953559213)) (lf 7181459523) (lf 3391835)) (node (node (lf 120407194820755) (lf 1026915279751823404) (lf 120407194820755) (lf 120407194820755)) (node (lf 125358554259650) (lf 126450951569480) (lf 125358554259650) (lf 125358554259650)) (lf 827437) (lf 819749699509993516)) (node (node (lf 55528894341157) (lf 1008905279020417076) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731143) (lf 1103489670241091596) (lf 7449731143) (lf 7449731143)) (lf 1810621) (lf 954868679756480519)) (node (node (lf 3154468903) (lf 8412634131997808754742) (lf 3154468903) (lf 3154468903)) (node (lf 2040023) (lf 11140382740) (lf 2040023) (lf 2040023)) (lf 3309863) (lf 1117018059967332359))) (node (node (node (lf 385041) (lf 8412670146501176623132) (lf 385041) (lf 385041)) (node (lf 12953575607) (lf 8412634137495366893632) (lf 12953575607) (lf 12953575607)) (lf 1099005867797004484) (lf 3424615)) (node (node (lf 121506572230797) (lf 1026915279751938092) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 8486529206778466173004) (lf 57729259987013) (lf 57729259987013)) (lf 15973810352) (lf 94567328989228)) (node (node (lf 10846928735012479320070) (lf 981883680853655604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750395977) (lf 1103512762401538096) (lf 53331750395977) (lf 53331750395977)) (lf 3449251) (lf 125353654517832)) (node (node (lf 1369121227842879504) (lf 8412697182392592056374) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 990912328639266970) (lf 91269800181786) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359035) (lf 8412490002516081475612))) (node (node (node (lf 1204243) (lf 1026906484061798428) (lf 1204243) (lf 1204243)) (node (lf 12953567408) (lf 981890278997311552) (lf 12953567408) (lf 12953567408)) (lf 9076870068535266394310) (lf 3449251)) (node (node (lf 12819095707) (lf 963864885371519020) (lf 12819095707) (lf 12819095707)) (node (lf 981897982089117834) (lf 9150593983432754987092) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023603) (lf 1026919677798285323)) (node (node (lf 58827831894059) (lf 9150539922645040398388) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151171) (lf 909804095509004300) (lf 5839151171) (lf 5839151171)) (lf 3195157) (lf 1008922871206674443)) (node (node (lf 3691405331) (lf 1026926274868150330) (lf 3691405331) (lf 3691405331)) (node (lf 53332690001999) (lf 127554355527716) (lf 53332690001999) (lf 53332690001999)) (lf 3227973) (lf 9150395794262824747036)))) (node (node (node (node (lf 1409392645) (lf 85769020981276) (lf 1409392645) (lf 1409392645)) (node (lf 104465887019174) (lf 1035944469373550650) (lf 104465887019174) (lf 104465887019174)) (node (lf 193520556818512) (lf 7305793455477668479024) (lf 193520556818512) (lf 193520556818512)) (lf 3342673)) (node (node (lf 10256632915856606773254) (lf 7896026213243641315372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55530505183301) (lf 1035944469373550664) (lf 55530505183301) (lf 55530505183301)) (lf 7449960523) (lf 963856087935844363)) (node (node (lf 12013838499) (lf 7896026217641687826484) (lf 12013838499) (lf 12013838499)) (node (lf 936861435992506508) (lf 1026940568922259546) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023639) (lf 117653516009483)) (node (node (lf 97318390243469) (lf 1008906378532044854) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 111060070252556) (lf 52232641470535) (lf 52232641470535)) (lf 3211553) (lf 1035947767908483083))) (node (node (node (lf 1400971) (lf 1035913683047874588) (lf 1400971) (lf 1400971)) (node (lf 12684992669) (lf 126450951569466) (lf 12684992669) (lf 12684992669)) (lf 15369789603) (lf 3539291)) (node (node (lf 981870491076804746) (lf 864785691287486508) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 56629748359235) (lf 8486457149184428113996) (lf 56629748359235) (lf 56629748359235)) (lf 1648378493627318350) (lf 954857684640038923)) (node (node (lf 10773348927599370608644) (lf 1116991671687921716) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14027448519) (lf 134703328296980) (lf 14027448519) (lf 14027448519)) (lf 16577716415) (lf 1026926277485690944)) (node (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 136354475983060) (lf 10334978070) (lf 136354475983060) (lf 136354475983060)) (lf 3178801) (lf 126453166194790))) (node (node (node (lf 1433739) (lf 8412679153700431380508) (lf 1433739) (lf 1433739)) (node (lf 12819292319) (lf 8043735284817523802176) (lf 12819292319) (lf 12819292319)) (lf 1892455) (lf 3457387)) (node (node (lf 990895282651873420) (lf 7896125292435443646508) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1477237857281687620) (lf 9150621000632472748108) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 974931) (lf 819754091852234763)) (node (node (lf 15503646887) (lf 98963160629300) (lf 15503646887) (lf 15503646887)) (node (lf 12396576851988690042896) (lf 16443326538) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178765) (lf 963882476215304203)) (node (node (lf 1450159) (lf 8412724203990356328502) (lf 1450159) (lf 1450159)) (node (lf 14832853197) (lf 127553684439066) (lf 14832853197) (lf 14832853197)) (lf 3522875) (lf 6715425576528734748700))) (node (node (node (lf 1812127763) (lf 6715425585324827770924) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 8486529200181396406336) (lf 5033730115) (lf 5033730115)) (lf 9076870068535266164902) (lf 3187075)) (node (node (lf 53330676293663) (lf 981879283881033772) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535388921869) (lf 1035944469642133588) (lf 44535388921869) (lf 44535388921869)) (lf 1108019663920054450) (lf 1116991671687872523)) (node (node (lf 95669055742090) (lf 8265123228703135580212) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698586323) (lf 792710503452557324) (lf 14698586323) (lf 14698586323)) (lf 3211543) (lf 1035944471856726100)) (node (node (lf 12282388643) (lf 116553870278714) (lf 12282388643) (lf 12282388643)) (node (lf 12913148743045081579550) (lf 107763280150566) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227975) (lf 7527091322972686172188)))) (node (node (node (node (lf 4630683653) (lf 7896071240443822080028) (lf 4630683653) (lf 4630683653)) (node (lf 135252682399910) (lf 1026938369496236090) (lf 135252682399910) (lf 135252682399910)) (node (lf 193520556703776) (lf 127556637229126) (lf 193520556703776) (lf 193520556703776)) (lf 3424597)) (node (node (lf 50031738724379) (lf 8486322023603420708908) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 117654858416200) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7181262891) (lf 1026906483658555403)) (node (node (lf 15235080355) (lf 8486322028001467220020) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 1026943867457142880) (lf 5436465227) (lf 5436465227)) (lf 2039929) (lf 125353654517818)) (node (node (lf 846773498580123788) (lf 8412580088802280210486) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12618104422856248672278) (lf 8781532961585907662860) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178789) (lf 1035951066443415563))) (node (node (node (lf 80999653353768227677749252) (lf 8043699236229295472668) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356244527) (lf 981890277923422272) (lf 35738356244527) (lf 35738356244527)) (lf 57731139264581) (lf 3342687)) (node (node (lf 18143888236557) (lf 8043645201829859950636) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 8412679180088710447180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911023) (lf 1008900883859898412)) (node (node (lf 125905692565667) (lf 7896071253637961613364) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 16443015204) (lf 14966972619) (lf 14966972619)) (lf 16510599358) (lf 1116998268757737483)) (node (node (lf 16040468655) (lf 954863183674900534) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275482) (lf 792723697592205334) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326257) (lf 136348770959466))) (node (node (node (lf 1695919) (lf 8486484144393913319452) (lf 1695919) (lf 1695919)) (node (lf 175926223028272) (lf 954868681233039424) (lf 175926223028272) (lf 175926223028272)) (lf 61029808136231) (lf 3359091)) (node (node (lf 2214846491) (lf 918828889097732140) (lf 2214846491) (lf 2214846491)) (node (lf 58829979639883) (lf 8265123246295321624660) (lf 58829979639883) (lf 58829979639883)) (lf 679987) (lf 98960878764043)) (node (node (lf 1450151) (lf 8412634130898297126964) (lf 1450151) (lf 1450151)) (node (lf 14027448525) (lf 16443621486) (lf 14027448525) (lf 14027448525)) (lf 3326221) (lf 112157300195339)) (node (node (lf 12953460909) (lf 1026920777712959542) (lf 12953460909) (lf 12953460909)) (node (lf 15101304989) (lf 882802288551657504) (lf 15101304989) (lf 15101304989)) (lf 3375425) (lf 7527082315773431414812))) (node (node (node (lf 14161240211) (lf 7527082324569524437036) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 1116998268758081600) (lf 14161584323) (lf 14161584323)) (lf 66527500755017) (lf 774704900767711243)) (node (node (lf 53330676293649) (lf 1008900881645305900) (lf 53330676293649) (lf 53330676293649)) (node (lf 5436448837) (lf 8486484176279750525014) (lf 5436448837) (lf 5436448837)) (lf 2007221) (lf 1026920777309929479)) (node (node (lf 26941055131685) (lf 8412724202890844700724) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 7453178237092054122508) (lf 14430134419) (lf 14430134419)) (lf 3326231) (lf 981902375839809622)) (node (node (lf 169328347856916) (lf 136347495497786) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101321431) (lf 122056931524646) (lf 15101321431) (lf 15101321431)) (lf 3457353) (lf 8264961085922410414108))))) (node (node (node (node (node (lf 1204363) (lf 85766739279900) (lf 1204363) (lf 1204363)) (node (lf 134152566751396) (lf 1026932871938015290) (lf 134152566751396) (lf 134152566751396)) (node (lf 14967070927) (lf 108863060230186) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 29139004465157) (lf 810742498040643628) (lf 29139004465157) (lf 29139004465157)) (node (lf 14161633475) (lf 1026932871938015304) (lf 14161633475) (lf 14161633475)) (lf 15638257893) (lf 85765799510027)) (node (node (lf 1335331) (lf 9150620983040286703660) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 1026938369899003990) (lf 112713566560397) (lf 112713566560397)) (lf 7986798679) (lf 100064887128118)) (node (node (lf 26941055082509) (lf 1026919678201331764) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647172) (lf 91268860657676) (lf 186922681647172) (lf 186922681647172)) (lf 3326235) (lf 1035945568885194763))) (node (node (node (lf 1138699) (lf 864776897476165660) (lf 1138699) (lf 1138699)) (node (lf 1414164371814563866) (lf 1026943867054456890) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 8560172060188781084734) (lf 1859683) (lf 1859683)) (lf 3424599)) (node (node (lf 87421711769747) (lf 954857684640153644) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377247941) (lf 123152416637000) (lf 125908377247941) (lf 125908377247941)) (lf 876621) (lf 1116978477548142603)) (node (node (lf 29140078338083) (lf 954862082686664756) (lf 29140078338083) (lf 29140078338083)) (node (lf 6375989323) (lf 1117018059967381604) (lf 6375989323) (lf 6375989323)) (lf 136905708437736) (lf 136348770959418)) (node (node (lf 3288719399) (lf 7822338321638029361206) (lf 3288719399) (lf 3288719399)) (node (lf 16711868629) (lf 93461307195412) (lf 16711868629) (lf 16711868629)) (lf 3162407) (lf 1035953267949748324))) (node (node (node (lf 112160656171146) (lf 9150503880653881835548) (lf 112160656171146) (lf 112160656171146)) (node (lf 11732412989545260630046) (lf 7896125303430559924288) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6778560549) (lf 3539297)) (node (node (lf 1279038238836817932) (lf 954857684640268332) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 126458200178887) (lf 8412724216084984234060) (lf 126458200178887) (lf 126458200178887)) (lf 16040730801) (lf 1035922481624170540)) (node (node (lf 125906229502117) (lf 864790091615698996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 1103512761730449446) (lf 1712209) (lf 1712209)) (lf 3227907) (lf 119852807815179)) (node (node (lf 16040583343) (lf 8486466144289054965814) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253867210) (lf 10335027226) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522869) (lf 7527046286976412385308))) (node (node (node (lf 3288604689) (lf 1008892085552283676) (lf 3288604689) (lf 3288604689)) (node (lf 106115624304816) (lf 9150548936441364922432) (lf 106115624304816) (lf 106115624304816)) (lf 131407277777095) (lf 3375481)) (node (node (lf 4228112411) (lf 954857686116761644) (lf 4228112411) (lf 4228112411)) (node (lf 8043708269824413548682) (lf 8412724220483030745172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007219) (lf 981883684142137396)) (node (node (lf 127555161342116) (lf 8265096207105371308084) (lf 127555161342116) (lf 127555161342116)) (node (lf 5839167571) (lf 1103512763877933126) (lf 5839167571) (lf 5839167571)) (lf 3293455) (lf 981901273039798283)) (node (node (lf 3557187603) (lf 963875879145439290) (lf 3557187603) (lf 3557187603)) (node (lf 53332690034775) (lf 91270471270436) (lf 53332690034775) (lf 53332690034775)) (lf 3547567) (lf 8412526031313100505116)))) (node (node (node (node (lf 1597587) (lf 1008892084880883740) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578662) (lf 981901273039798330) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8265145767599913156766) (lf 108863462883376) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244369)) (node (node (lf 10182836931262867980292) (lf 819749695013699628) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 46734143692867) (lf 981901273039798344) (lf 46734143692867) (lf 46734143692867)) (lf 1908965) (lf 954848888546885639)) (node (node (lf 2886000675) (lf 819754093060210740) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301325) (lf 8486511200076538052698) (lf 121510062301325) (lf 121510062301325)) (lf 16712130791) (lf 112155286781959)) (node (node (lf 103915460059301) (lf 1116991671688314932) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916741) (lf 8560054939110678544396) (lf 14295916741) (lf 14295916741)) (lf 3490077) (lf 1008926172627337306))) (node (node (node (lf 614411) (lf 981870486714122268) (lf 614411) (lf 614411)) (node (lf 12953559197) (lf 1035953265466703930) (lf 12953559197) (lf 12953559197)) (lf 7181459491) (lf 3440987)) (node (node (lf 711654513434574986) (lf 1035922479140782124) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125358554316997) (lf 136347495776328) (lf 125358554316997) (lf 125358554316997)) (lf 630829) (lf 94567328596012)) (node (node (lf 55528894275589) (lf 1026919677798334516) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449862223) (lf 1103496267310956556) (lf 7449862223) (lf 7449862223)) (lf 16376365244) (lf 954868679756480523)) (node (node (lf 4228243499) (lf 8486421108292781178934) (lf 4228243499) (lf 4228243499)) (node (lf 1843413) (lf 11408850964) (lf 1843413) (lf 1843413)) (lf 3162411) (lf 1117018059967332363))) (node (node (node (lf 385031) (lf 8486457122796149047324) (lf 385031) (lf 385031)) (node (lf 12953575599) (lf 8486421113790339317824) (lf 12953575599) (lf 12953575599)) (lf 1099005867797004452) (lf 3457383)) (node (node (lf 103364630364300) (lf 94565114118188) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729796874311) (lf 1026932872340865100) (lf 57729796874311) (lf 57729796874311)) (lf 15973613744) (lf 1116987273641295883)) (node (node (lf 10847144907794593103878) (lf 1008905279020531764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750363153) (lf 16443228222) (lf 53331750363153) (lf 53331750363153)) (lf 3514795) (lf 126453166161992)) (node (node (lf 1369129474381430800) (lf 8486484158687564480566) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 999919527894007962) (lf 93468823470106) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391803) (lf 8486276978811053899804))) (node (node (node (lf 1543675923) (lf 9150611967044938924060) (lf 1543675923) (lf 1543675923)) (node (lf 12953551024) (lf 9150566950839874437184) (lf 12953551024) (lf 12953551024)) (lf 9076870068535266394278) (lf 3473785)) (node (node (lf 14966579355) (lf 9150548925446248644652) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 8486529211176512684116) (lf 1679437) (lf 1679437)) (lf 1859795) (lf 1026919680415924276)) (node (node (lf 58827831861283) (lf 8265105214304626065460) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107586627) (lf 693631310174011404) (lf 6107586627) (lf 6107586627)) (lf 3227925) (lf 1026937269984591883)) (node (node (lf 12282405043) (lf 105560230330426) (lf 12282405043) (lf 12282405043)) (node (lf 53332690001951) (lf 93469628776486) (lf 53332690001951) (lf 53332690001951)) (lf 3342661) (lf 819740897981153308)))) (node (node (node (node (lf 2483134469) (lf 864776895194464284) (lf 2483134469) (lf 2483134469)) (node (lf 1107989974220161190) (lf 116555346772026) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520556818464) (lf 8560172052492199690288) (lf 193520556818464) (lf 193520556818464)) (lf 3277139)) (node (node (lf 10256777031044682629126) (lf 8043600165833586163756) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042054213) (lf 116555346772040) (lf 55531042054213) (lf 55531042054213)) (lf 7449960491) (lf 981870486713761803)) (node (node (lf 15235063971) (lf 8043600170231632674868) (lf 15235063971) (lf 15235063971)) (node (lf 990906280989769868) (lf 9150612001129799385178) (lf 990906280989769868) (lf 990906280989769868)) (lf 2023607) (lf 119852807700491)) (node (node (lf 103915460010125) (lf 1026920777309962294) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834326425623) (lf 122055186694156) (lf 47834326425623) (lf 47834326425623)) (lf 3244321) (lf 1035947770391609434))) (node (node (node (lf 1663115) (lf 85769021095964) (lf 1663115) (lf 1663115)) (node (lf 864795044384964764) (lf 136347495776314) (lf 864795044384964764) (lf 864795044384964764)) (lf 15504007363) (lf 3211615)) (node (node (lf 981871590588432522) (lf 7527136367765052981292) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687899719) (lf 954875278302806092) (lf 56630687899719) (lf 56630687899719)) (lf 1648378493627121710) (lf 954857688331354156)) (node (node (lf 11611185315) (lf 864790089333997620) (lf 11611185315) (lf 11611185315)) (node (lf 14966989007) (lf 2007062) (lf 14966989007) (lf 14966989007)) (lf 16040845503) (lf 1035933474257109003)) (node (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 909811792090447894) (lf 1794139) (lf 1794139)) (lf 3211569) (lf 1117019159478976523))) (node (node (node (lf 1695883) (lf 963856089278496796) (lf 1695883) (lf 1695883)) (node (lf 864796144030826654) (lf 8265096213702441074752) (lf 864796144030826654) (lf 864796144030826654)) (lf 61029942616135) (lf 3285391)) (node (node (lf 990895282651873420) (lf 8265060173910305767468) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663051) (lf 1117004865827848268) (lf 1663051) (lf 1663051)) (lf 974899) (lf 98959939239947)) (node (node (lf 1035927981531652258) (lf 7822338320538517733428) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396644407632502292496) (lf 16443375696) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3195149) (lf 981896874993221643)) (node (node (lf 12953460911) (lf 1008906379203444790) (lf 12953460911) (lf 12953460911)) (node (lf 14832853149) (lf 11006148640) (lf 14832853149) (lf 14832853149)) (lf 3244351) (lf 810733698726395932))) (node (node (node (lf 5570224147) (lf 810742494819418156) (lf 5570224147) (lf 5570224147)) (node (lf 5033746499) (lf 1026926275271098432) (lf 5033746499) (lf 5033746499)) (lf 1908841) (lf 3219847)) (node (node (lf 35736342732817) (lf 9150566939844758159404) (lf 35736342732817) (lf 35736342732817)) (node (lf 5167996997) (lf 1117009263874359380) (lf 5167996997) (lf 5167996997)) (lf 2040053) (lf 100059450884107)) (node (node (lf 94569476931722) (lf 8412697181293080428596) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 9395421196) (lf 14295916739) (lf 14295916739)) (lf 3227927) (lf 116557561544788)) (node (node (lf 12282388627) (lf 123151745351738) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195727) (lf 108862791794726) (lf 123710025195727) (lf 123710025195727)) (lf 3260743) (lf 7822239228152575868956)))) (node (node (node (node (lf 4630814725) (lf 8043645193033766928412) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974220161190) (lf 117654858416186) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321437) (lf 130855172161606) (lf 15101321437) (lf 15101321437)) (lf 3473749)) (node (node (lf 50031738740763) (lf 819749697295401004) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681079912863791333380) (lf 1026940568519524424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61030076604459) (lf 1026906486276390940)) (node (node (lf 12013887651) (lf 819754095341912116) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 9150612004428334268512) (lf 5436465223) (lf 5436465223)) (lf 206716307161192) (lf 126450682773515)) (node (node (lf 846771849111306380) (lf 864791191127326774) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104419007622332438) (lf 8560199054298754662412) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195173) (lf 1035951068926492768))) (node (node (node (lf 81000833945388945089052676) (lf 8265060165114212745244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356244511) (lf 1008911876090298432) (lf 35738356244511) (lf 35738356244511)) (lf 6778806341) (lf 3408225)) (node (node (lf 15944730714125) (lf 8412580083304722071596) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 963882477557563468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1958095) (lf 1026915279751708679)) (node (node (lf 125906229436579) (lf 8043645206227906461748) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040714443) (lf 1103489671851704356) (lf 16040714443) (lf 16040714443)) (lf 15973728446) (lf 1116998270033264704)) (node (node (lf 11745452199) (lf 9150539923744552026166) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224209946) (lf 11140382742) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375413) (lf 6641602571436743295004))) (node (node (node (lf 113261375897738) (lf 981870487788011548) (lf 113261375897738) (lf 113261375897738)) (node (lf 175926223028256) (lf 9150539929242110165056) (lf 175926223028256) (lf 175926223028256)) (lf 108203214782563847118798918) (lf 3391859)) (node (node (lf 2214846487) (lf 9150503889449974857772) (lf 2214846487) (lf 2214846487)) (node (lf 99739700883462732043010058) (lf 8412697198885266473044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1666396739890462770) (lf 918833285130780683)) (node (node (lf 1908903) (lf 8486421107193269551156) (lf 1908903) (lf 1908903)) (node (lf 15101206735) (lf 1103490773510832196) (lf 15101206735) (lf 15101206735)) (lf 3162383) (lf 112159515033676)) (node (node (lf 1581233) (lf 9150611981338590085174) (lf 1581233) (lf 1581233)) (node (lf 14832804045) (lf 12751192096) (lf 14832804045) (lf 14832804045)) (lf 3408193) (lf 7822230220953321111580))) (node (node (node (lf 115460667555987) (lf 7822230229749414133804) (lf 115460667555987) (lf 115460667555987)) (node (lf 15235326147) (lf 954875276826345544) (lf 15235326147) (lf 15235326147)) (lf 66527500738633) (lf 774704907143184412)) (node (node (lf 10625612834976808796176) (lf 8486529189186280128556) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388872717) (lf 9150566962934502342742) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 1026920777309929483)) (node (node (lf 26941055131661) (lf 8486511179185817124916) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 765688905285763084) (lf 14698569923) (lf 14698569923)) (lf 3162395) (lf 1008923970718318603)) (node (node (lf 1387137825643986964) (lf 954875276826345530) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321423) (lf 127554489745446) (lf 15101321423) (lf 15101321423)) (lf 3490121) (lf 8412535038512355262492))))))
set_option maxRecDepth 524288 in
private def p22503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30ee61d8256992f15c40024c818a9216fa61dc1c70a7119ee3008cfa8cf3145429c4677987615e45d54675838e095a314c62909bd19b618680488ccb09e4156466384fe09f427a466186460d5232ec51507fa14e232dc1a502fa042c66681708cb316842d9421d80c6155c01e4215842a13b410e45ad8b5a0af232bc029192d19560118cae8ca3018466341cf8352073a327c0df19f116a60d685a8814700ac051414d80460532020c029008105c60168170814b00ac05242bd804a0af201ec02900790b8601782e08577009415d42bf804a0afa04bc021012d02660108098812b008404a42df805e0b7a01fc029007d193633686608c9719b432646278cda189a2c5c6790b15151e33285468c8b199432845a18cca16822b7c6650add180633a8cee8a8319d42a045e78cea18022f2c5e70bc917562f385d48b8f179c2e345918bce1642321c6450c8518ce32286328c53191431446218c8a18822ffc6450bfd163e322858e8c7b196c32a463b8cb6193a2fec65b0bf9152633d8548866319ec19846398cf6192a2edc5db0c7918562ed86148bdf176c2f746178c7619622d2c63b0b490dc632b83708c13195c31c45998cae16622a2c6770a8917ae33b85ea8b3f19dc2cf44df8cc6137a2a4c65d09bd0dc630b83708663182419840058a9200122a3c547000915162a280048a8315040024c5b838205e261dc02319012eae03a8021196d0b9e01b82e6809300c4024444f89f2113a103c4fd040d0ba601b82e882f300d40bc4173806a05ca0bac03502e905de01a8176808f00c4023404b8062012a229c4f908a5114627c8450872313ec1c8420589fa0812104c4fd0411080e27e82028a4f13dc2934b85806630ea058c033016102be01980ae816b00cc05a40d18502316a067c0d10a5a033a5b6cb85017a02ec5b64b85970a02fc5d54cfb8c160d5a303c5db0c0d15fe33a857e99f301bc04a4cf789121332621c035188533d60358542829f008c0a74565866e133a028c56500a1331619b805e992f331402045718cae15c207fc25b01fd157e0288c970abd33ce0ea805e990306b464046038cee180a175c03705d532e60288cb9012d0bb601b82ec8acf096c40b44b980a2159c31d8659097115a62b4805099e308ec07f4cef8abe0142657ccaf029d197e33c865f09bd073e12d81ce8bb3195c2ec4ced8aee160a65ac00500a232d42a245ed8cca17b22fdc5db0bf5331666280508ac315840284581844201442c080a2823300d408c4ceb837e098a674c36b07ce0ef22e7c6790b9d339e30a85db0ab906fe33585e0823304640df81788a9f153c3104ce598ca105a316c6790c5917362bb85b28aa7154c2e6466b8cda19aa671c56700a1186e33c861a99c3078c0fe4cdf8386133266ecc9d03f5336e0f181fa99b3171c2f386731871335e2e385e70ce6148a66ac2250b9a19ec333852099a3078c66845b182e2014465a85b08b5f19d42d74cd3817603fa668c1fb023a0892667c67b0b9916de64e85208aaf16dc2ab4ccd8b6216de2db81cc993f327c2904cbd8cee155a2d4c02d0046043c65e81710b52332e33b85b09993008c65e4cc781ba02f4028803f198b157c33a85549987018c0c381cc808b00c40224cc18f9e1fa4096886a8ac7158c02845f980a20af42b185f58cca17d22d6c5ad0c7617e265fc54b039932f6087814e8a8701442af85430b6a073265dc5570b6f19dc2db45bb8b7601422bbc6650aed32e62bb86650ac516ee2b284690129152e2a585ba8ae719d42b945858cae161265bc0e50129169e33a85a68be319d42f845818b0232d633b85608b57164c08040b3806602ca2bcc5790cae16aa659c5950adb19dc2b64cb183be09ba656c0351959194e33c8652995f16b4028854b0acd32b60e081749903043c0a640b7806602da2e5c4bb0a7515462a885ca823b32042e6411b8236047427a4cab871232a631085230a9f153c3384ca783be1342652c50108fa147a651c09d0185328631081e30a9e17140fe4c7398e6173264fc1fd193b19a42e0c6790b81326e3348522992313f4648454d8cd615342f0825c9933072412e4c978a86182c1aa4c9586ce0e22649c507056e0e6a648c1ef0409323e27b84930a4d323626e81fc991703ec20b4c898c3a0e222eec3690779154e2a985dd04bd321e12f82110bba172633d85c8990b105430d86790c7d320e07d825e8b87170c12f854d0bc1320633d85be98ff07840fe4c7d87aa14ba330c66109bd31ee2c6861d8cda1872315c62b0cf6162263cc50d0a7531de30c8c758cf618aa639c67b0ccd31c61cd86190c4b19ec3124c6b98d613d2637c58d18db19b42e141d783ae017a635c00d001e10e2623c4e3188d31a6117852e98cf147c20a8c658cd619b4320444d89f21132631c367070d318600782a898bf07342d386750b693176116852e8bef17dc234c6570af11196161846508d213d208bc0570025045608a811709e9316e19d82c098b3132c26881bd18af0d1402f4c55863a0d5a629c3db0635314627e814508a5313e19a82c0989b0f8c625c2350a5d31262728c47845e31161f1852e9887070c0ba46498cf21922620c4e5187f0f6c2974c3d8a06148a61dc07d016130e62828522986f0ddc1bc8012986b07a411d8222986704640df815698630f9c1b583ba985f0d34616c2b705a5) (ReplayFast.packedGroup 6 0x374628685269b9f08d46b24dcd8b8207f2622c2331889372e1eb852e990b32141c34dc9886211ca314c5070c52324a643c0e501ce321a091c4ef09e6048a0a7c1b5029d045e08b82c29b8f0d0c1614dc58a2e14ea6e1c5470b6605c26e0c28909e936fe0728075017632ba6dec6c50a4936ee11a8d24887b16fc2e385490ce610f428f4db9877a36de31580c49b6b12ec28985389b67140428f4db18a3636aa6cac4d509ae36526d7c3dd084936b628b824d0a7936ae1bd83c71aae0e926d4c1f30405127e5f78bf9093e30026cec50f0a4d34b6696818a9b3700c401a8147033d34b6018803503b205040cd4c5182820822357cc0b173205fc609418b83163674357439d8c4a0e725d0c4a90da1062e0c586b716d72dac36845cb8a26172a5b5c4a90f791c1e0c38b8a8d7700dc01983d707951ade2868c8e8d5b0f6c5d044df89be18841c3418b8d5a062c35b8d8c8d730f8c18b46b780ae015402980331a5a1aa62578d9a8317062c35684ad006e00c425784a91b361eac3bb83df054e0c620c5c6ad031612a425687aa83171adc31080310d52022c1c484d50a462dac0c586688d53123c27c84af0d52366c0ef822b18a214bc18584d08d6f19c461c87068d5b1ab435c86b703d2141435d4da797522e8c05e8b6a96ff0f445bf46bb806e00d429186691b421acc35d865f0d9a126424d8c088d7700dc019836506d234ac35d46b98d721ab235ec6690b82338235ccda7006200cc35c867f045e035a35ccd8b0d76027461c86690c5a0ebc1d486bd19d21ae26d3c3df1b4b36843594da399ae07f26d0c4a70d99367e0a1819a9b3b12a43914cd999b207f225cc32909712e9e33485c119b52e8601b803106c20c5a5bfc03700660fe41e54b69806a2e845b480bd017e2e9a5b4cba1006200d45b480bb16fd366e254875e9b330da41c44d8b806e00cc1e98d8a9b2f17143108c949b2b0e246c9c1fd1b23171c3114d8f806200d40ce4d8b86ea0f326a2c2311a892f161168d8a974300c401a803316f22f140608ba09b1b12a43524d8b806200d46c547b5806e00cc1e7c37b08060f3a354c6a909521bca363c7b509521b1a6c5c1d9033935160a0819e8aa3141410885230aa219ca383c4a90e0d13661168d4489a7145429e439b89a613641cd418b8b82062c100411f823e048427a4d8987ce361e316863f082d36160248235008d360e01181090a81360617482ed1aff0f546ae4d7d831a01226bdc343058d35e65cc8015176535de3628c3888d70d0c29c428587420a1429c846b058535d61dc82de9ae716142ad803e9ae306ec12b44b7893e12da6b7c07b016d35b62ef825e9973008465c45578aae01026b5c3a106820b1a6abc33b1aad35a607681c104ad359e63685e09acb0f8c02180d89ac70f642974d618a22357e24685269abb0dec1e44d5b851a0e1a6acc4f70a5d355e14082c29aab010c0d04d53860e09ec1544d5189e211426a7c375072135360a382029a970a9c1c84d498a360e926a1c1df099909f6277844d04fa0aa26a0c1ef040d34d61538450991317446368ce098f3146c10c47b787ca0f223d9c63f08291e9621a80128f3b00ac0178d2f06d2322431747878c7e190430d866b0712135429147598d4207f238fc4350866004a350c4d70a4518f627583c68c6313e429743c38c621a843ce863d07fa1e1c1ff84011a6a1d641b084cb0786133a380c1d300bd0f0e01383c30c5e19ac38087b718f206ec02f470188ee140c290463d8c7a18c631887b28c7b0f0c317866b0e0214e2318c3c30c6218f431a85d5005600bc01684b10946136c114871e8f2b13043b9c4bf00bd1c0628b850d0e0230e43db46c5837e097a1e1c6a10f3a1b141e18d350eb21cde1b08424878700ac01783e507f20ff43ca878706d60f0a378c08b018d1b16015802f07a20f643b946a18de21e942e986331a821a842c78d390e6e14b46a186c51a8b07741374d41805600bc1f083d70ee51e9637887a50d420f8c3ac8d35894e1eca3b9c7951a5e1dca3d2c7a50e6e34e42c785e30b1231d407d8d351a7f08e412f4d358de234d4015802f0a7a0f941df87b30f2a129c69f47a58de2350429682688de31e9438f8d450d4200ac01684f90a5e350c362823118ba1bc439b81e31a7208a46a3cccf0b1135166a287a58f4a12943d94d4589f214bc11a86c51a8712a43d94d41805600b411c82270e3d34fe1ea87589a7b078c1144d3b822605ca133c1d904cd34e601580291a6f03ec0624d358a1a1edc28b84ff0e021c7c015802d03d208a4699c5d11a6319ac2914d2f86d20f02696c3e3045e017c06ac03101a934ae1ea83cc9a5309e41604d278ae6155201ec0c1007934961ee80d89a470dec1e34d2180f602ba03ec0af016601f41e34cbf997e15ea68fc43909e934761f0852e9a37145c29c4d19850a0a0c27a4581805a06bc2c045a587b60c4a098c1310b4a15ea68bc6630551345619a82c29a270ffc688c4bf0a71343e1b483ba9a1b0f9c0804d0b83de080a684c51507fa14f22d5c5730b55341e0d885629a0b0f7c2974d03846a067a680c1bb198b03c46624659821605c432c813284e709cc15d4cff820200fc65e859498af071c62b4cfd8ade156267cc1e3044533be17f803e99db025c2348004999b0cd41b14cc784f20aa265bc28f012132be04b8ced0149)) (q (ReplayFast.packedGroup 6 0x3d1e19e840e870700441c14f4587ce105a7a1c161089d3d0602d83629e7f3874207853e9e7b0cf4175487b90f612a44aa4f3b98ea0ef279cc3d71ab13cde14684529e6b0f8c6ac4f33867a0ba2798c29318c53cbe1a383e5082917a62a085e9053d3cb61de8f2b87ca14f2794c4b1099d32a62828ca89e4f0f946da4ec789522242654cca91c19234e46984af094e239a469cab70952234a75ecec71d793c3600882a891af235c7864f258546114277acef516313bfe77f8af69e472c4c1b48aec8f6733a41f387b29e430bac78fc33d067e3b3a06ac03301a939f673e83189e3b06e40b94cb3812232cc0804f1b84f60ba2765c3e70f6630c275fcecb1d7d3c6628c81550862121c2374f1786ca0e4246bc4a9094e235a78ac47308de3c4e1a182c09e2332741004f0f93ba12ac4d84f0d959612bc47e4f0b895a230a784c34d082906fe07d81be9e0f10d409d844e9cbb10c472e4f0589623c0e2158ef29e030ea458449ad894e26b22a6c54d0a413bfe25488e89dfb3ac44114efb86ce2bfa562cb1509562b1277cc297070d3bde0f0865f19353bd625488f69b27364c1c64ef3856e11f477985228c7318e43334ef38cde18ec22f4ee1894a3b82778c1e10a121522777c4ad110d26364c4847b13193bb625488b88f4b1e942274c9984723262471c8e31dda12b45784eed8952238e47184a511cd3bae24784d08f8b1f1425488369dd3263c25488889dcf109c092844e9b230d9c6c88c7e9d5f10c428c8eae8f9b1f34771c4a51dc51f363e6886c9dcb12b44844e839d0630e2771c4ad0fa13b8625488be9dbf12943e6c4a90f993b760ef84ce9db712a44814ed99d623b5e7688ed5910e12b44c34ed386c2132a647c511191d3b4625284a911053b3e286853890ff21fc254896a9a8711dc6a14ecd894e1f1a096c12d1b8307840fd4287850e3702765c4a70952237a764c48f09953b1e25484a710f93b160e488dd868e134246cc8d91d8a12b425588dc9d8b24042578ace9d8712bc4224ec189d60f2275fc909095e2b5a46cc4a7094a12a446c4ebd910e12bc4b04ebb85521142752c1e11d493ae62538a449d6f129c2528ab29d6b07240cc4eb388f236ca758c08b1cc13abe0aa84729cc336547304e8783b63a1a756ceab163a12ac5654eab894e12945634e919d2221b274ace9514ed3aa625384a515a13a9e25384a514991f7625387dc9d4b04940fd4ea39d3e0ba2144c28904f63a86247844c9c8f10c47234e9f86660cfc2674e9d86660ba274dc5170a793a664ae84a7130d3236646838a9d2f12ac55b4e9589562942749c4ab15ad3a4625588449d1f0a646314e899d12261c746c4ab12c13a2e25284a710813a2625384a512b93a1e0a1819895f70da41b38afa9d0b0da46ef4e8383c233726a3c6f11a8e3892740c4a50dd91e76045879c9cff145427a4c9d993a149273ec2ed06ba0c6a632c41718ca147a6c3c0fb1b0d39ee07d8e79847635da3d9c62d0f6539de04d8d3c9ceb39d457b4ceb99d6148a73ac4a515e539ce2528b169ce3076c0d04e6f8a0a1482736c28905d939ae1b481e31bbf10ac2808dde9ccb0cfc0e18e649cd30a2413d844c9ccf14f428b891e82430484089844e9ccb05e400882ec990307846408c7e9cc704942284e618a4638ae33485c10c3638aa6c8cd910711397e66e85249cbb121c2264e5b892238fa72cc37d09e9359e6b382629caf01ac2af41bf84c606fc2904e4986ce392272ac4a514b1394e270852e9ca312944be4cab86ce32aa727cd3d023a336a726c1e308561522725c29718c539260458caa9c8f121c2274e458c4219c46524cab8a0632aa6f0cde11871390e0ee84ce9c8311f458d4e3f8286114a71ec143089d37960458de5071938ee07d80c29c73129452e4e37898e11ba71ac50d0a7938ce247844e9c632b9c2528aea9c5f25f425289809c5b123c2294e2b991a0e22714c989094a263a1d1c4a512850a161d182848b03039c2c04cff80c233fa70dc5031c35315e0188c569bef01c46fb4def802e37ba677c06519dd00f600a803c839f019c0e74e13863a384a6fcc0151bf1376e1f18dda840b08ac102464f8042193a6cdc2311b3536862578da09c4f1c6c712c02b005a34f2711c3450386017a710c341074234a22a7c54f1879122e2458dd09c3f09346e24e1d8a2a14ea6aec4031ab9386e1b3839e9c332544549808b1065385e1ba83c89c2b09e46274e1384ea0bc416f4dc788ce371a68dcd1b04ad312e1ee8c4a9c230634022414f88ba053a2d0c5590b4204ca707c3df072138361b4838699ff005467f4e0b8a9a1492704c59b0c2a0d5a703c0df00ce32e2702c3850769380e0748399012d380607480949bff0f5418b4dfd861e14ba6fdc4230a5d37e60608061007d37de00a80bf012137d62b7858299ff030467f4cfd802a018467e4df3889a37c627783908bff130c29c42d58a3e17fc16a4def830e01026f6c3f10bb615f26f5c109029937a60b58c349bcf153c2924de58c46171c1004cc9835a33226f1c1870a85335e66b8ce09bc319a42e08c7e9bbf147c2a48666988b10c4227465189fa31122ffc5ff0ce111d6015865088e311d4274847099fb030467e4ddd86e60f7c6a54ddb80860c6a6ecc27705bd375e11e82229bab17040fd46bd8d7a149267ec03f19fa02426e9c3671925) (q (ReplayFast.packedGroup 6 0x1c1e01b8031062e3e5c1a3828d1909095e02b800b0976197416041598ec6129c3de405580aa323c81087091b3e056401a87bd0f721b44383872702d6095a383d0210e12367c36887bd0e4e05ac01880350e0d1c2602a8c8f03b62daa12bcbef08b6301a0acc055204211dc7574055a04211dc5d080551c8e05646e44055974240840b0847703be113c274852700aa014c12b800902ae1c2439f87270f7208ec7ff4dc98a2637225d0d02108ee37443de8ba11b3f00c401a8d9ea04b0154029818b04ad1c1e0ad8706a04702f408050219fc21ef425287b083f3004400781f8a03f05540ed848902cd40760a08deea0370f8411786309be30f7c1538df11a692de6007837f1a562de41e342e385c60fdc1e35019886a04f469a5017846205040cc4679880619e20f3c1e7010207f26eacbc50315192603780e9012d11263248dd509b61122088c109022207ea2dbc5050b6e37025a6c1df14ad069e0da81a71699405665e8df895232a440458830a0270c341575011861a011a807c4f909ee13f44c4808b10dd1b1628286c4a01b102c688466589f213ec332500b89821332804c1e302d608a275ac23b186a09740b48eb49a3b13ec11a8d1ca00f0e840684267845a09341334e599cb2004a7cfc4bb09063e7c26550058a2a103429e500183ca07f27dbc24d04d932ce27d8fb698cf140c1f38c6698e301bc06f8cb296f7318c1b38c70817f400405f8b7aa0070f841c8500181822dea7ffcc1908b62fca7fec1c302f13fee19a82c69ff33e6c29e4b7b970202ec5bd40bf817e2f1a2d0c017030e16846774103820616e62cc85b89fef01d404b4ff5823e05ca7f9c277064a0af278dc3331e353fc60f4822496f303bc05745ef805a00ac5bc433b8bde1572164c431090a113a109c33b05020b22011c0210046084a7f7c22d03b206627f6c5770a8e0db47be4feb87a20fe41e4454f8a9e318a7f4c4bb08d93f9e1178cb09fcb336c45246b39fc21acc46f4fe3863a0d527f0c4771ba11ace7f084770d663d3a288c5110a4d3f8646d847d11893f7e0a282069fbb18fc1318fdb9d8a107267cc16919f1092e125826c9fb3077c24784cc825704ac66d4fd7845a099a7b3c4031ecd16f603581cd06aa18542de4fd5864a09dc15d4fd380e203740524fd188423dca7e3cfc70bbd385e1e98e169f9f3cac20b4fcd845e13ec68e4d979b2e33827e5c2391e553f261f2841699cb339461e441b8ce61794338864301fa106c0358262829f0cb4084814e9f8f173c7e04fc5813a33a27e1c08b18fd31a61eb8c689f83078c11243a586f6100c1d24fbf97ee3ef61cc8bfc9f7713c4274821a9f73078c2a44fb787a614ba7dac1e90476083a7d9c1dd09993ec602381a09f5f047c0bc4def8466082262bc0f118ad33be0318dee807b018401e4c8787ae33ba25cc02f097116ee01085ba8b5b0374643418f831e044a0a7c45d0b5a053a7d6c0df1ef9359e6b38ce09f330f447cc4fab8a1a14e40e38e349f5304940b4819a9f4f131c29f4c9b8766326c4f14f9f9b6a12ec2e584831a0213327a7cf4f0b95326e64d8421075e0eac4de89a513923e7c334861b1e620d844d84fa5811633827d0c2310a5d326e7d0865d13923e9c21283f9075e0ecc4e889bd13c626941b585031f4a326a7d3cfa10cba27241e889d106d60f644de89a51f4a19a41d9841f1f3e278a7d0cfa10766278a7d0cfa11a1227241d789bd134a0d9c7d28669097632944f04fa58c3618b47d2842507ca0fe44e88e0d07760a3414982d7062626c27d2c3db070e0a4c4d84fa3880210927d0c537084a0f641ed89a507660eac4de89b113c627241498c630c4219c47cfcca51b6a2782637cc6f19c11b1636285209f3b0b8c1e34f9b84a2093c02f4f9987f21092738c2350086050c7384f97806200dc18c4f95806600dc1e64d159aae34541894e599eea39627c9c2a708993c5628c81551e293e4621982a508993e3e229844f08660aa27c3cbe91f0d3e3627884e904313e2e1178d249f130dd41bc80b6897b10d409e844e8233046425e846e824304840bc44bd897a05e275dc4351d75074e0cf81a103a605e27c3c8c3116f129c45b4f85868e30b27c1c17d04b93e06152837707213dfe25784a914152fa625784a914a11c1e602870717d13d8e01b8f7e99df02ac7b14177803233ba089c11302ed2bfe07680b6951b2bfc5468b0a9eff09ec0094ebb80223aea7bec06f012d170e2e181fa9ef70da426f4efb9e660f3256dcadb1df62b927bcc0a907913a7e74f82ea9eef13447bb84cc9cb3146c72c41f183e207cc0094f7583ea3dd27b3c37b1ecd3dde19c83629eeb07dc0094f73866e0d8a7b8c34d08393dbe6d4820303e2004a7b6c0a901a5029e05380ce86fb146c1be81f709e93dae1ee852e8d73010c35c4f699a920ed27b3c3d7078d3d960f181e113293d8e1c083c89ec30dfc1744ac184f20b12546c2d915810a6614c829715193d7e3ca853895b70da41b58ada887b141421e4f5d85420e427adc0690abd0e761ce86669eb304e40094f578a36086a7aac36908563bda7a9c4a914ed3d4648184a9164d3d3e25d8db5099a3d3668084ca9e77179c2aa4445895a1294484443d83c2152426f843d0cce07ec222851e9def141477b46099e7616fa1f8c0510c120fc27a5c1e10a1619327a4c2971c19) (ReplayFast.packedGroup 6 0x145429a89470d6e263c3f584770cea36d429e898b0472140429186710ce6190c2f2841d1d8a09823f5c6b7131e1fac4b985031c8a260433a8535128e31941f289331b7a14d44a382390476399a3f5c6b7131e1fac11c86750a6a3c6a3f5c5150cea1adc4c78e451302172c29e898b07ca140463246759c8a260433a89870a6a251c07d87eb12aa373c74649559daa19d672289810a6a251c6b9896b01f61fac4aa867512e61adc4c786f31f3e262c6e8866f0cce17f43128f6f12f2400c14682a7185e25824bcce4513020d941ba8c9307ce25e26b9c6751c8a1adc70246759dde186c29a89471c8a260407d87eb0de60ea44b58fa112aa19d44bc8e0d051a0a4c4b0848f1ae51d2620a83bb068e0b5c3a44fa18de63e7a777c6f30cd237447cf898a9ba31adc4c785010a4535ce1f18631089a13bc2788d730e3e032c03f4d51854e11342779002923f12346e848878cd2173c7f845358a6a261c7ec86f30a6a261c7cf898b1f4225cc4aa8d7b056e1adc4c7847d091e307229ac6b7131e14d46da898b1d6619a42148dad123e3f8c4b985031dde35446d089328a6b1bcc256888703ba3f5c12782510a6a15927f1ceef0a2a40343798fe3081a075c1168f9b04d53f8e28a900d0de63fe27d0c515201a1bcc5e04d5186ce35427bcc4bb1c3d35464b5836b1aa225e2688c4071a213dbe379847708fa3d1e7a7898a873b0e7428f4f1b9b7a251a785c2391d353abe11d8ff1017635da722ceaf1b6a262c785896112aa0ecc1d583af131e25cc4b58e451e613c2e757873787b61cda757c4211d5e132c267848f03b63b52764c2a71cb93abe37984010f2937fe214847b08bd040e03381029b93022c0614dc7894a3c2a3a6c07d07951016202874c96e73ff40cd4771891e38f22d8c02d0b61061e0c3877116e507fe0f181fe9b4f12944674da183d2197a19dc40307aa36c200cc019053a0cec01f41038206073a6cfc0df02012f067cd90050f290e6e283839b08c51e5e19e8796977702bc05a80ef078d061e01c87711776061c5e04d8f801a00443d282ac97d7061c0bf8bea987730ec29e4d75864e35d26c6c1511ead09260a98249042935ce22684331cf935461168cb29a331c7c0a38450858b34641624d2d828e14b46968b0f9aa2080a05ec3fb0e99029600c8061017a35cc0524af981e2172a4e5c37306ee3c524e0c1d5201523c60ee84d08f1f08c47b7477d845608221fec77d0a022c3c2e5877d0a022c3c1fe850513963c6458685050efa272c12a82530f1e140c57c84ff095a23c480687010ac91df61fe865d0a0614144e084ff0a7614e4200877d07fe094c02f4d4d846a034a685c1ef1ead34261188d4c95fb08c40a08d0a939f066c0d0852d1cca0c5a1fec4bb07f91e5e13d82ec87fb140458785010a0a273c2818afd07fa342412a879709fe3d7a6a2c40d1a9132860778f468ceb0f5c28a8d5d080619e429e80a91b6219d21c6c08b19420e32696c2a51edd34ae1ea8d0d89fa3e82681c233040533c62b7809099cf12945154c078286391a5e4c32101d618025d2c06717492ef607680ce97530c140254ba58356158a5bac2791b8d12de19484b696e30cdc210840e96db00340bc4b67859609ca5a2c3d907211ee618e827505c11e7e0d2817c81c303840d4860085030a0462746638cc6004a0e6c1c3067e0ba4008817882fb05f40e6479986063c6a3c9cc891f81040e12d80e10205159602f87950aca34423bbc1db202d1dd605f8da68ee31dc40c1817d16e91dc65b8817f17791d8e52f8829011625223a8c9030e9f12ac46f474d87ae3de23a4c3e30625168e05f8ba88ae315c42d1473f85e23f8a2c2c73f033d025e07284690b0a166404b8d0d01491d163a2845908b62d9a3a2cb4708ae2d12363cce706a91ac613d82ac896f06c425b42bb80060aea051c0750ab215542ad85770afe16645d58cf1014519fe25883471d9111b607d8ca284af10c425d851304ae11b202ac67f16d2015423b86b108fa1b1c384c431097636d4289870908d91ac635884a90ea11c7625284ad0d9919fe02a867f08fe12943a8467f8cfe00c401a87490dde1d140ed8d8f033608d4092869f0e3a027466882390b961d323a4cbc90e8b1b0c25487aa81ab08cc1f080d48cff19fc5e4876300aa1d143a7879308fe1d223a7c7450cfe01543a4847d174a1e5a3a6c0550e9e1d3423e87a68e9700240a4873f0f711d16019803707aa0f2c1f28d2b06f60d946c580550062002c23b86ad1bfe313c3ba877108fa1d14383874a8eeb13bc2758fe88ee31dd4383879e8cff19fc3cc80310066033c68186988cff00c401980cf0ee219fc3418d030de519fe0188033019e1ddc6c6867f16d3076c6cf47779b162da45b68c07093a1dda603ceb100a91dc60188033019e301c5b68b690ee2127437947719a0634b46c580551d621dc2696c05508fe1d42681cb69093a2db2639cc3918e630d2642cc911a592f2601880351a892e960a28e4696db00dc018803316da2e945e480c116f9301e34f84a50d492e9601b803100662db45d24ba187be0a9c7cb4b6b806200d4681473f80121cfa3dcc2351b1d1d8e3548da10d651d3e02a847f08f21d3a39fc1db0291015e01b8031062d015639f805500ae002c6da82c28e7f1cfc02a800b0012001c08b473f80aa4084384ce211cb9)))) (q (q (ReplayFast.packedGroup 6 0x78c1f9852309aa166c2ef8fdc8b37173c31682290cb20f021f9c0fb03c619a433886730b16173c32185e51a6e08a47b882630216168216ec0fb03c6149472f86690ce604942c585cf0bca34dc114826300723c6a01ec3a902fa0eac6a48235007a0b7456e809d10950b761d583a9046a2a446a4817d03c6022c42c836905ba1494334861b1c1a397c1468125088e218c22888670862377c43242dd88fe11f44318c0710c900f61d583a9046a2a446a4817d01260e4c01e823907e6022c3fe88590a360da429e83e5077a18bc636866b19b61494652812508ee0b7466543f382fa0e4c6a483ab075208d4548803d047a08e4049884b136e021c040851b200a3714059876b04b608540ae8bd2807b05ec6688fc11a7e17442e985cf0cd6163c31985df0a4a148c652825d088613541fe8067077a0f04071832707e618dc2ed8cbd0b3600f408086f115d2301c573476b82f635241d5823515ba1dac3b6884b013a14f41f28d4b03c6031401c8d5b04c6177c2e085cf0c5a29fa6adc1c90a7a0f9411a83ab1096352456e809d0a56356c69e8e4f0ba60494319819b077a070c1b28fae9ab707240b4819b024a336c2df8c75077e12745754d4b83c616342c48c6d18ea333c53fccdb077a0efc114836f093a042c6e14659893a19623cbc1c907ca08d44168d49151e02740f180390f2e106431f85c10b9e336c7d482288f2f00e42968347060229fc18d8797062d1d6607d85df0bc6162c31686431a6e0efc20c80650eb134fe7e3825e9997332c23f85cb1069332e2e5886a92473f2c6de46898a3614f216ecc4510c905f61d4822d046208d40be8d490756024c2dc851b05ba24b43eb892b124e03ec1b48689051a0e1c311861b0bca201e31f8c8b07ca201669f853c8d1308c411a851d100a08c411a82dd124e352449583690fae0eac496822d02fa248c77c86210c3619c431f8ca519163c9c49842dd85ba352411a808b101a0da434482310a3a201c66586210ce21494652847f10263e7c6324ccb846a08c41c38ef9051a20166b98c6485bb08d4405822d046205f41d58a1101f6024c2dc851d13ea0b7423e847f142a301c63242dd846a14741188dbd0472378c7c684a50ee23192049c805045a08c411a809302fa0eac665808b05ba24b2665c3851a9208d428e8231101a1f5c65483691d060a342238ef7024a3194443c42708a1201611a8093100a0ea44054805845a08c411a809302fa0eac1d48a1105bb03ec1058c391aee19c411c8643200a145464583e5187505f6402892101160ea44f240939a9208b411a80930a0a08c40be82dd103e1f641b48e831dee148c0928441084e19a4411861b1ab6114216ec08b127e02741b481e90a0a148c33485cf1b4208a424d826082fb0eac6a4822d046a024c282852d0a4619a4316817d1b420ea452a881b013a0f0424c8a5c82fb0d940be83a914b905f628285230ce2190c33485cf094a129c443817d05ba027452a8a491bba29aa16ecff104720ea452b8f5d082d05f628284a5094e221c29186690c5a173c0f4817d017608e416e48879036208c6a5881885bb08a424e83a914aa1454107c53d07ca0efa0bec50502fa148c05d888682fb0ea440d409383d214141c9817b04763f4c61c8d770aa219a4333867300de3eb42e7862d0b9217942ba857b186a3fc4107825d199615b42a5802d017636fc0d6810f00ce381c0b882dd07760da40be8e8301253f4e1c9823b03d230e46bb85510cd219cc071806f1f5a173c2f28577186a3fc412e8597005a069405d8dbf00ce381c1f48100997f32fc0724b738286076c22984cd097b12f4775901116e53e8611d86c49e3705a478d4f6f824a31127b6c4f109de01fa637ca41094a290a4c9c70109a1242e25282608fdf02740458c6e8c1302743048ce08b73242c3f7808b1325072e09b8012820b019c0e585b902090ca601783291c0d1d66180831d0cad178612f85df0bc2170433587588d43366404e86190c42333c33886a104493d761f284d29e8f39844f24f1b8392066a777c5cf0451292e11d8ff0947f292c1498a3e9dab348463580ae9d1b125c0b84e73894a2a5a733c297071939162528a0a9c7f25f43f380fb128537661b084d09a93376411a837b0a5a14ac20186791a760f1c19f82851a913766116852d080637646ae4c6f98de372271ec4911c7938161468d729bdb09846f1c8150116285a6ecc5150a7a03b461d41b3836606bc5f74dd1834a19626b9c48f1c7d354e146838c9a770dec2018d5d0a2a14f473f80ed1a413286411808b14b11ede04d87b698cb24bc50988111d6228ca235c40b08d5046627884ed09e6047c08c407b80f602d2588ce73163124ce58684a516211c2606e89328907120c38442578906095a5bcc2e516f12d9e1928dd88f730bc43dc42c589c60b124c7c31f16cd262e1ef8f5c85c70f44171498781763f4a4c0c515201917be01485ee92f3140c779497387ae3db24b5c27905060e424b0cded1ef925560688e15062d251e1e28ca09267018481147eb8752354a072c0e51fed1bce13d8307055519d60318de28a6b070c69d42c589d213c416242618fd611dc33a86b7131e39144c08535128e09844b98503187a19c43218fdb19d5098635b898f1c8a26043f584770cea1bcc13083e5082e190433585230a023d1a130ce451302) (q (ReplayFast.packedGroup 6 0x17142c786430186032469c8c8b083a039c19083010cea00042d041318cd219c42c585c10c860324800841d0602168200bc0fb0bc206a40e4817b0a4a3c443348671024a162c32180c30192322c20e80e70072005c031834706420c0432b870f139e133a05ac03d07563524118822d026202d44968921125608841d48926844303ec6cc87871916188c1f285e50a2a201205ac3ab1a9208c401e822112ea0ea44b380b50c32366205ac52d046208d46a483ab007a04c411083a9016a25d44b38369013a31d469783bd05ae0f9412286690b16031c01c82fb0632256a122c94f194a36d44bf40b592ea259c1b4828d071618843388245016a02745d142458dd2003c29182ad0a023e7c4bf4221875204c46a48231045a088449f80fb0dce00f44b28787083a105c28a8557068e0f9423b853d047226044c98d7704aa245a110c131046208b401e809d044203ec12283a91276366463b85dc848b03ec1f285150a7a08e435082448443328c2c685890b22163c335861d18ea191c2f18d99044209161d4893a8443027412f8263047208ec12283e5044109161d48689122508860e483bd083213541a3852108ee1342107c3e5191505f624e8260826b09ec6c04131846a08c41d587e50fae08b43ec839302f604c43ea823b03d230e46bb85510cd219cc07e85cf0bca30d47f8825d034a32fa098c23504620eac3f2822d0fb2146c09887db0aae08d4118847f08fa1f9c60387e8826308c411a87db046a08c409883a90fbd04c611a8231075608b46a487e3007a36643108671194a1fa4603890b1c7d04362448f4e8127361c2ee403d841e146c1d58231046a00f4116809300aa1ba436d8683013303ec2ab4093846a3524107807b007a08c41d48093072604d404c87df0fb61f8c1b4810d05b61f9c29281430cd2186c706828d0776114204cc17b017e02ec0c98197176a2f3c5e5806f0132006c0858130826b083c11a8d4900f608c41d4803d045a05f4049839302f62ee45e3806f013215d42b6859f044208e4122809d017e24fc4b2894d032e36f4044847f026a2f5a122c03d046208b404982350fb21f6c16d8dbc84432ee40378bc717be0854110815b17b62f5c0c9801b0b46023a03dc07b016603b463c420f807a024c118890f012608c401e8d49122e08b41d582350faa243448c80fb0752244c28a820f1236155c23e8c071239083e1b4810c82df129c4ae403d875200f2079cfc1045208e431b820e807b08b401e82dd14ba05f401e83ab1a9208b411a82dd14ae295440d82b305860dbc26a80931336146c699809d0102021c396872f03c63f041148239035e05bc7958547077e175c316863f082e03cc12242c389aa08b411a881b013a078c52e8d33093a08a2159c22d007a08d416e80931336146c0be8d4914aa206c04e83ab14ae0acc0f1852b07e60df416180b50b5e18fc1a485d10ba618cc1e08a5d0e6212643268f9f08c918de24e8a5c86930274396872f03c63f041148239035e3cac20a841700d203cc06082450bae17642bb80510c9e0d2418e8b6f148a0c1c5db45af8b9e18b47e0859b9f960ef21f9c42714ba0fcc21884658a02296a1f9c64d0ba218bc114849d07810b0e228844d024a11dc16142dd845a352411a803d0116207c1b482b302fa078c16e812507e611dc29286690c36383414684510862209c6ef882487e7114c622844f051a2094213850109bd0b761168d49046a00f4045881f06d205f40f18cdb0b8e19cc16e8524856700f46a48235045a0acc1c2808b1942207c1b4810d102d0b0e5d3852485670ea4116803d051f38e452c410d88fe379c77c403d846a0acc045803d1a9205f40f18093021a1fec41782db1cbe049414782c310b60cc6252885e8587352411a83a910be352411a885d0a4a19c432186990a2a14742958ddf094e0d9441e898106620a8c1618f751a8a13d405983bb9eda1c7a198cd49075614b4295845308a213c42198e6d08ca0c4c7978f68851f08d434c885f094a3e7c42d410d8566022c0468085075205f40f1809306d20b742928e5f0cd204942e7861b0c5a3894706828d088e0cc41478293021a0fcc111843108a1088e11a886d0b9636d411c83e5044612741dd410d8a4a0494334823502f6140432f8427021a114434d85410ad7167409943f39a9208d429688010d4621ac421845109de10cc21a8d151a8a02cc7b68012866308d41188e1908a220dc2188ddf10690b7611a83a9012608c423b805505b63d3c41a850108f2148c70c86690ee2109c32f42db88fe11f402a8477046a3d3c400886b0ee2076c7c684cd04aa1e52159c3a9046a0b74349882d056611fc23e884d1f3e213a159c03d0a4a19cc2f286690b9e05f40f18e5f0036199c6a482350752024c16e87f70a361a44416868f109205ec2ab80f501fa0fcc11c8fc104460974038810b034a02442b585af0a82180474682db07d20d2c159833087e708d434990050f2a371216ec03d1a920ea404980fb05ba26d4547851b07e6155e2928dbd0ce208e43218fce87e71da423b847d1e9e2b8216ec17d007a03ec04080870752024c0bd809d1a7e08e411e823f05ba0fcc4d087430e82146c29e83e50eb2352c13187971a6d0fce23b80fb013a34fc11e847f07e6336c2e285c10b1e190c2ef8d371ee2098c031855687e703ec04e8d3f047a) (ReplayFast.packedGroup 6 0x24a2ebc833154a03ec4fc809309f62a6c351863d1cf20f9454f89a31b6a175c70b46db875e024a351caa519ca2a6a2ebc5170bae14f2350cdb707811a3e28a84030a791a2620186368817102c02f424d849a40947cd4683880214f205bcaff200a02da33ac0eb0a85067e11a819e8cd730ec5de853c8cb313bc4e543f393020fca2d7c5af12a1193e092864d83b6135231fc2391c3918f67a286410a0634c2049c6b70125175e07680af07023b52236c3f91fd63d841e5409388da024c2cd83d50bae100c6da86368baf024c2cd863f0c7a16c469585d68c7b024c2cd863f0c7a34ac222463f8b36373c2ee40bd845e0f5c05e852e8b4312ac2d0463d95562a6c70c8caa8c6f14546d546298c7a154a310c5170bf314f412a8f5e817b2dfc1fc84e509c202f47af45578aae2a1a2f0c22f1e711696356836108021c043ca84ce81271adc04945a391a212a455740938bba1364049846d9ce62a4a049c5dd0b4616942cd85e10126373c2eb417982f23ff40e0853a8127178404984a51541024e32884a5154e20dc5578a4301f6027404983e507ce36d454e8aad0a2a11b475945e1953e2aac5208aa50bc225447588dcf106517863288833013a03ec04983e507ce2a6c28a853d047235dc57e89a28b47168c2eec4450b6312b46d345a38b360f6c68685b10b46175e2528261106e3ac455745b18b360f6c6868aab12a2168c2d7ce191cc116964fc84a513f5168e0218dba833f010c0cf459b8b362a1c2d0c4a51515167e2528aae8b3712ac2abc4a715510e0e28b8dc51a0214e204fc09f014232d2006c00d07050a6654c82991555154e1fc85388a8f340c27990028a370f4c6a744ed84763e0c61a44d781a6361406744d5846a355225ecfcb1aed127611d825e88db19cc2f2880488cb0dd45c24205840a1df423281f31eb20c6c10284f313162362134cf9b04d111961158c84888b2aa425488cc8887281425788aa88330a9c1ef8df287fb095480243f397823e6c70e43eb83c6170466d8ee70cbd0fa62d28046877f00040cc43bd973203045f143a78a5609ba1c5c029005e2df21bec02d005200bc5c6436f986e0e42196c025065a17e21a4c3dd1a990c8e08781ad02e10c6e1188c5086030cfc17442dd806a388a16dca89156a0a5c56642c3974e147a159c4fb1a0908961918e568443033c06c83d715fd06be01681a50ac505f627684f108dd04d60228316826304c456884af120504c6256874e823b11147a840b5846a02d2079c36b07ce18a203dc1f700fd00061d68235000201ec05ac1ff016901ee1d580011a920eb40d7817d00f628b40798b13013a0e140458fa5023a16fc2e289d918ea333c2c7851b026101ee03d8001075a352458c84a503fe2c5a03dc221013605f403d808b035e03ec00083ad0a5a027411286230c36164431f80c9007227f420b8f71083a0f945068347062e0c6c4c08134844b01ec0be808b1b3108860be807b011606bc07d80011a920eb46e4858d18da18746cc8fa5144901ee0d780fb000235241d683a915ca286404e82351a9200041d681af1432088403d8bc68443030c4df41af82fa00041d58d49046a08b429681af13d629a44108a73013a0e9c52b8fa501160da42df85c518ea163c3108d2f0de20e2c16b8039051a0c6451f41af9a9208b411a817d000206bc537881f13d20e9c52a822114d6399c51e4221835e35241168235000229bc1d38a5513d2207c0be8d531cb507fe0ed848f044a13320d7c3ad000208b40d783a914bd06be0be8001046a08c4116817b035e0eb44f8809d105106be1d68369070a27c4414873b0ec608846cc8fc11a7a186431181af18ea16442e383bd1a5e37240ff83e907d6127407c810b0b61091604e8a4a82fb0eb46a48231046a00043f6897b126a02740be82450c5a17741d4896c848b0004118822d046a0eac0be89490fda260c31f8c8a82fb08c411683ab07ca00046a4897b1306145429e8239046a1fb44a480fb02fa35b2112c2350286123c25e8d7282fb08c449a82350fda02742e7862d044a089c26e817d0781088e07780b28443174430e8d98823b31fc08e8a4a82633f0471d823916263c8c79640f387522bb2061c23b0aa6292a05ac86f094a21ca000c00101e500f602a84771e9d00066a4803d016a0004061813119c216fc6678c7503c6335c26a84ff07fa02742cd8224826333842e386730b8a190c07d85251ace107423b8ec4818702d401e800119c2171c33985bf199e31d406181e31a9208d41d48e6119ae1494652884909aa11fc4278c070445030e1d480b5007a00040798ce10b8a163c0618d491cc204c42368a8e826300f405a82351cc220b2079cd49045a08d405a8001007a0ea47308ce10b7e333c63a81e314aa206c098809d0a3603ca098cce10b8a18840f18d9919b2266a061c0b50002078c01e8d490186088404e813084430eac11a88308187030c05a803d0002078c6a4813187fa368a061c0b5007a000467085bf199e078c11282391a7a31d41d585150a7a0f941df849d154d005e6778cbb198500061d483ab007a02d40008e61142100066a480b5007a0ea400b82351cc200044054017875202d401e822d1e8d000607d800104c633ac2ef84d71b99000607d81c9002e11dc00082010b8a190c46e841c800303ec2f081a9088604c429184d703fa))) (q (ReplayFast.packedGroup 6 0x9aa3ecc84d192a21523e2c337067214e23d2c9b912363ac43ff47a38a0614144e247778a0a14044ed477194420f9c50e476d9d562c723b5c1371f611ace80287951c391016202840318751a0e5788eb110d919ae3e68ed911c5086628082188b5f1fd4253880288f33a0c4a041ff99ce289a0f9c1f31136129444f41f3895212b44ee403d83fe00f423b8145089e13c47ef403d812600f40ff81f300fe11dc0a0c7770282076c33542198a0614144e341f3807a07cc23e86b283e711e40ff84771e0e1e940f98fde83ff07fc10c876b07c216bc11a86828ed711dc2d78b7303fe024a2d7c1ff118a16bc2ee81ff843200f403f847f08fa1dac130891d130a1db41f08631203607fc4a2888502fa24c23b6c47f08fa261423b8b7308fa21623b5c47d08fe086401e877107c21db411a8631164611f423f807f07c208d431889db0a0a148c33485c10ed611f423f807f13b6076c75284d48f0f24d441084a711b6293c0be8a088ee311dc3b68b730fca00f43b8847716e51dc60bd847d078611fc03f87a313b621ac3ec82430f0d1db623c803d08fa1acc2d7c21908ee106223cc47d08fe00f43b842198eda086423c85af046a0f74341c631012516be23b887b012511e610c876d007a11dc2d78a9508f22dcc54945af84321db401e807f08ee1fb423c81db0b5e07fc341476d843200f43e2876d046a0f7431887e588fa11fc01e84771646076c3f2481383fe076c6b981431dd640440d047c584321f1423b881310f713e462681db1eed204e23e847f007a2c8c2538dcf15991e1e26c87868f8b086401e876d80fe11dc48181ff03b61a0e0a18e870cd730cc0b342db85260b6a10cc66b10f61a0c10c866b118e231210cc2190cd719ac23e803d10b119ae34188130f8a1db4335888e918f015423b8ed306c2376425f8daf080233ca335c477138201fc741812508a6113c2748d13119a10046d7866d0cd5223e23e847f007a23fc5918a2f02fa1e1a3e2c47d007a01fc49a468391f621ec47d87c5111e3a0c092809308ee114c227828d084e3bdc4a48683118e27d454b817d14751a0e28285230cd2186c7418125012638341b388c50d06245c46588c90806321a48bc4a9030a27ec6398a42911f01fc3f9c9a50952223a3e2c8fb04331fcc6f087c5011608623f9c07f13423ac43f948fb88fa00f448b892710b211dc03f803d08fa24d474181251292141429186730bca19a42e7894d12a6241445788dd11f5254e25484ed1469253653d84a9118125262278c471f1d24d64f084a91139249e23e847f0ee1245e23e803d1026216613084a91109204e01e890308fa01fc23b8917124e21642828de11d06148c04586690ce61f3c40988250b9e17942764859807a2bd452d885902fa2852493cf0703be3a0c09281671382055a48bc9bb1d622002481c47d08fe175a467c13f186d231648188c5094e233a481c4a9095e2a2a472c1451bdd08260a28208848730e433985e50ce2190c2828c8301f609041218ceb083a0d3c1a5854291bb30e433985e50cce1724282823b18e639e47da825d02da332407e8c5e919b015402f476d88ee077c6ec866380923e2a1c1c4a904c1086654b84a9118d05f60b58c72823313f40a087770232080a03fc17d0eda145c27c805508ee0e0c7c88f071eea198c61b84f5043201fc22582550a36400c059486583fe3a1a42cc8c708fa23923b6c76d0492145c02a8253109f344c02f48498a3a0ed21c1c383097e094c28b805508ee113c278805f106f095410c438380aa11dc2658383099920ce31084d090630ff44c0805f04a7094c2608dc4905f100c691482d8276004a414c3fb08491ace359882195a612bc48246b3894e12a4359480b815601fa3f6c835152a3ac44a9438f871e13d23d2c05508ee1e92331c4f900aa11dc38f866308991e96009871f05470a8c226468380aa11dc22982a30f4918861ae805e8493145c12a868282fb092428b8d1302fa015423b809308fe11f45918621080233cc3f2cdd90ed51f7e7fd804b17251f6623f8e408efb0d9c7dc4249849205f4049847f08fa2c8c3b68d1d095223fa3b6c51d0eda0ed23b5c4a7159909263b5817d04921df458d42498ed605f4124877d10d51e5e2588dc484931dac12480930a2e05f423e876d160a30f433886730c8617943ac424984921dac0be878794ea1df623e80928ee323fc2548b228edb11dc4e0805507fa260402f476b88fe024a3b4c4ab094a2b4a3b1c4ad094a24123accc8b1f96320a125c8ad095228c2124c47703be092c6a1824909a2015419c805e880b0dec202474f802205ca3a0c2791e2505f63a0815508ee3d5c25d817c8e871294428474182aa146423b8471897636d421bc46f08e210dc1a082c08e7729842528a648e63078c0928cdc8db7371c36d472d81e2017a387cdad068a387a373c1f704351b6e7a988be8baf2bbc4c28eb110d517361b086b90d62376a2d8c22d056516862e680e48aaf0d1c72144458116327a049c6b7088a16c42eb8445012608b415985a0888b111404985d7045a0acc2ab46a38a2e36b4688840903ae3eda2ebc5d70b3f167c55545d798de024c2eb86db0b6212944fd86a30b420acc0008a9d154e30f407d86731cf233942f289a507ca3c2c64146a39a3a129441b45a587fe16922ebc4450126347436d85d70752) (q (ReplayFast.packedGroup 6 0x494042816f0a0a14846f886670b92078401184a9094e05f441d8abb0eaa090c540417d8a0a0204253803d0b6e04940428e4702de14846f881e10cce05f42b885cd15922b0c215836b1de1173625384a90a0a148433385c903c2008c33886430cd2162c6458d3907ce090c5414571905620fc421883d07bb10ac079417d810200f42db8125010a05bc6f883d31f02254c04d85050a4219a42e78a4b0cce17240f084a70952008c40489f30e22090c502416f82de021203ac5b70a0a148433485c118fe006c0f086670b92173c0be823b149631cc1088075021604cc2b8809082df0f8468e803d0b6e049472385050a4237c4337863b0bfa1e1c25484a7118a10ac46a867f111d02161ee80850b9a175c252816f03e23b422ebc66b03e21ca22e6c08507ba141401e85210cd2186c2eb84a512e23b444b489511e6217344ae45d789520214282803d0a4212941ee86670c4a19bc31d85d70d5a373c47185dd11d6083408688fe8baf129c2828081007a148433485b7024a129433985e50b9e236411a85e8810b0f74040851d0d3602142528e3f1cf23192042c69b07ba1414040803d0a4219cc2f286670c4a19bc31d84a5094e1cac758869f10aa0214106810d0bad1cae28e8ae7109a320c11d8c648e533adc7588e8a8d37129434d84a71da2373c4ae469b894a0f742828081007a148433985e50cd2173c0f085b7024a12a434d88e311f223ac1b388ad1bbe237234dc4a7046a373c2f4ceb5140d0f761d783a301020f742d2c4a509523b7c2ee86c111f21afc12143dd82f60e8c04084a507ba215458087810f06090c54d43dd894a00f404983dd1c7e39e449743dd8a0a148433385c90cd2173c2e0858b03c231fc01184a507ba218c7578a2687bb12940bd856b0d3e04341ee456b9a72090a1eec4a510d620442158979092e31ca1d1c081075e00f42828d1d0a4219a42e78093094a12a446388f9115a31cc46e8497093625e21cac28d0d350b5625488790f863f0c45c41f18b4a1cda0a0c5050a4219a42e084a51286208c7e18a5881ab3f7c0a284f11c6502060408505007a147c33786670c76189406a89030282226c25488b9116a153c106828d1cba25320a0c0d50102051c7238140825b0a9c28d41118fb2366c6848f8103e10356040831b0db5020606a803d025a0b54282851f0cce1894337863b0cd2186c040893d126e24ec631820d051a39744a240818876141428f86670c4a19bc31d86690b8231fc6e08125003612a472383951f86020451d8a530e5e296c21582b702223bc21cac817103a206c106882485ab04b416a84a7127212a41538d7310f10b5621d803d0a0a147c337863b0cd217043338dc1024a37c47238c7f003612a42538a390e52291c527881908560adc77880810223118c1b68d83022215aa096c12d007a3a9c1ef84a514c229041d182d485a719c4321866f0bfa10541ca82d287471cd408642d58a0a147c53a85e9056e0a3416a412d8746129477e8a5881ab035409683dd0c6208d445b84798d5a1cdc1b08401091e3162096c12d007a0354282851f0cd2186c23c8dcf11360d9c33386250e6e1ab41f28093094a324c0868a7488f30e142528948825b03541ee8505007a04b411980d3013611e41d7851f13ca23ec33481e91ddd04b601e80d50a0a11e428f86690b820ebc09644799b9e0ebc3a48a5881ab11e401e850501aa147c33386250cde18ec4b284a90e5621646e788ba90b30f8c25485050a3e199c312866f0c7619a430d8c63051a3e5c6e788b51f3e0834460472b894e2164523872b041a3e7c52749659d72373c776494994b229845208f3114991d262558a4488f33a9c6e78ee081ab25243a48965054e37c406a812508f119fe146867e8e9300f4282851f0ce2190c334862d12ca0a9c6f8900301aa146c09283651d0624fc49e83e70e91259649088b692a70dd477d8e16929334747704935894a26b209ec13d08a1236e0f088da92633a5c578492787c618c231fc1251be113160e484c50c7e0972490c235122f0f8431841998e020662481c119028205146f888b7895222da47dc9e502d622e246dc1e9124114662538a06825b296445c812d1275103628c887c8817103420548cf9d6a287a0a0c48f028108361b385050419233615b8e1a841b10ac6ef82b708c6083470d467f856e30b433f845e8bd3250c2f48a74918f23ac6f48a1c8bd310ac44744b38bd2240215cc42b09660ae422f489b895222ea447c6671e2e3bc2442c4a71d8d21ee257889e90b3129c51c48298e3e38ca410cf7f11611a6e1188da90d3510ce15b8c1c850b10cc14247ed87a220a2217c0091b1d0816115820481ab0354217446b86c2314a219c51508d5095e12b8f9e87170f545bc42a388660a8a1bbc02b071508961bb898a80ef01dc7f6409780ea025a073c1ab0449028e07380a281c3019c07047d99b3634b234dcd9b1a3117a62768a308a472774256889e8a3337a44924209890e3dbc74142058412081208cc5190462122408c45198a4607bc238c51902aa12247ab8470840f13cc1bc83771eb2081a2a3ce1713a1148e2e58489204a3d3a21ec3e11a9910be2a388cf200506560ca8048885b0d9c21e408d83d208a2042c5050a4619a430d869d0d36213442a87d906ce318c04680851dee10bc21685e88fcb026c062426b9f4e) (ReplayFast.packedGroup 6 0x12ac518808f83d208ec5258c351f6a15442d0832280f3023c0a0808500ea141401e85210cd219cc2f2861b0b9e08d409f82610b6e049475a8a1f06ce01e4631413f8a0a00f429086730bca19a430d85cf028e0e54467408f8282141401e85210cd2186c05c807503da1d745678abf0eb60d9c631829b052210fc216808f027e197a0f6c505007a1484334861b028201d40f684ab160e318c3388643046a0bf46338415158a0f941eb89730a5e138461d41ed96063a3c58e41418a0a00f429086690c5a01d40a0892115d62adc56c8235007a18c41eb8ae318620bcc633414180ea3474498408980ea3a52042c0750112141403a803d010a0ea452e851f0cd2186c11a84ab14ee290c318829307ae3834536408580ea021453240899b9e2942042c23500ea02146b28a50810b141403a803d0a3e19a430d8d1d14ba12ac6318e0514ed02061b48ca900f33bdc146888680830224020407583da03540a08505007a148433985e5010202140f683a9048a01d41d584a900f219c432186690b8208dc28a84830c620f5410140798f92238445380fb093901d6122808103da050401e83930172239403a84050906141429086670b9219a4254807910ee07841d140798b9e08ec5258e7901ba01e21d1c8af1d0a22a203ac245010207b41d48141007a02e421d84a900ea21fa122c08503da103404040798b9e14140f48a4b0746084403c8369195d080e1018fc3097a2202101c7cf0f7e3d543e541ed828202040f6820307561692101c0850ca202041d4814103da141401e85210cce172433485cf0b820e4c25284a91dae238c45681e118fe08ec5258e790746126c10841ed81020eac01e8081010a05046e781ed0752141429086710c8619a42e785151a56080c2528585097a289c1228b0c897b03ec25e8c8a8b0b129442d881106d20e8a101c5050a4219a42e784a5109a284c1228ade83db000428285210ce6179433485cf0a3a0ea42528c6504763ad436281250b6e38fa0a0c081010a0ea40a08eed03da12a445181e90906175c1ea868883db1b6c0a0c081010a050400081ed028e080c2c284f11e4916160a38d9b0f1d0b56706828d161d07b604080850282407416a8505007a148433485cf1a5612944118a6b06d227b40f4809d03da08a216ac3a91ca90506040803d02820ea42c285050a3e19a42e082d48b0b02042c283a90282120c20288db0bb917a6247836907d5177677685d7807a12a44a68e851179101628a84048b0b1b6c0a0c1410102103404244d387aa18c2206c001124e204a0a0c40d007a02146e78140881b0ea40404085810a0eac040419d806a00c40ce41eb89f23daa0cec58503390216040803d010a30e4338864303d6103425384a911ae134c3e3440d83d6103447288d8881b02041d481eb010a30e433485cf0b820e4c253840d03c231fc61c86690b9e12a446988a50476292c73c83a30aa2126e1b48dbe83d7021461c86730bca19a42e78081007a000424d81eb0bae051c75a84a71012281407d8d9b1b7a08e435945d7893602040428c390ce2190c01e8eab1d16134e07d8c8b1b7a0f9411c84d2893740740f5c081041a07aa119c3691de108361d485d683d702040008085187219cc2f286690b9e00f425384a512ba16dc0928eb50419021645b808510263a9a042c08100023a9c282803d075202140a3820309e2147c2288669051a05bc30d84a7148a3834524416f800204461eb8630810b02041d480011d4e00f446d8eb9094e18c41eb848314923a14527408181020354042408183d605bc0888505010200f429086690c36173c25284a911c63b7c47588ad1d5e32520f5c31b010905be0428651010a08cc0f58d2502de0122106c4a50a3107ae0888085010207ac24d80d504190e560a38394841b0bbc2ee8505007a148433886430cce1894337863b094a12a44718edf11d623e436086bf01f6322c6de8ceb083a0f941f683ef048201ac6da855f041a23fa2eec505007a148433886430cd212942ee85e9143a215473d8b008bd30d9c1d18811144e322c68683d50ee10e8e28283a28bbb284c7188e7b1099126e042865103d70444042808103d608c424d41eb8222021404081eb0936141401e85210ce6179433386250cde18ec33485cf028e3ad42538a0113fe391c4f9820d14110e561ca8c628937141401e85210cd212a425388d311aa22941b383a398e607b624d8da083d72364040816f094a14647558e7b1d1504fe0f681eb192d04461d78085074604446f88ba107be0a9c09f836e8223020404283a30bba044425484a711ae1f1c73d88a48bbb0f8424bc2330c610e8e042808107460c6c2d2416fa03a021624b816f08f20212047c61b0a0a0d9c64a865f03da023a0b7c16f109101d603a88a6892f05bc042803d092e120c25385050a42199c312866f0c76255c4ac894b041a257a2ebc1430485125e042816f007a16dc0928243891e3e3a0b7c3af02de0214040803d048615c41538e5d092e175c4b780fb1cf224a22ebc2a71cba141429086710c8619a409685d712fe25d4215836b1b4224b22ebcc8b01f60f9c73c892a8b9b322c3db8e3a892f1f843f4842b0fb625e424b8c730fad15c62478d50848705bc04082430fba129c4ad80fb1cf22492121c16f1a3a3af20b7c3af02dd05f670b86570fc905be040803d0b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x8d40f540818102008c18d81f28103008c03b8081094a1e92040c023126a373c0f94077875e01d604080d5004607cc0bd8077010201d41778023007a149433486670ce219cc252858b0c36189432185e5133a1bf437f89d5137219443ff80fb19161074131825f07ca0c8403581a901d618042af855501062714020809b1afe265c04e89cc808303ec71d80410189020e64a8c6301060b2c2dd8e1a8103022404280750046023c04080c909522262064c919136e000475889270ff90206047808501120204011803d0952224c43a8eb10f82222c0f18483080a227474288968103023c000817b010a022403a8023007a149433886730c861794064892701021b4c36a87d501f6322c20e8dbd04c60c84487834f035219d2040c03d004601d40428089011e000449385250cce19a430d80811d62398409f8387051a3974400842b0b7214047dc413f86d2134c3fd40818002032449385250ce6179433886430cd2162c0bd82ef0df21bec3fb80fb1906322c4d0841d04c606a407583e506420d3c02885610bb232f403c80870cae34dc04d8d7f010226d2064c90d13363ac449387f0811f02140448075004600f429286690cce186c064808f136e24644e18e491ce21ff2064c4a900460214044889310ea22541b38c630a060a3472e888b1c9a2272047c5250ce6179433886430cce1894334861b05de023c73880c90da61b5448989150faa325463180fb1916020c146841d1b7a098c19083ef1cba06a4035891d0b7623342af40c99ce203244d98eb10ff10326738808f0a4a19cc2f286710c8619a430d82ef0192381463140c98a061be437d87f701f6320c64581bf0906107411c81a901d60f9419089bb00d614fc782855e811f24344cd8eb11b9e1fc2044c08500ea008c25281f31b9e1e92042c02300ea01dc5d082a707be12a404480851131022601e80230a4a19c432186670c4a19bc31d86690b8201d403b84a9054e0ea41ef808910ea225444686ab0ae2397478b85030f8222740df87f301f6079c645842b05723bcc15b81ab083a0fbc1cf834f0b75022603a8ba1054e0f7c042d01906dd01de011803d094a12a40f9899d13aa01dc1d489c480ef1bfc37e85250ce6179433886430a0634743ff80fb1906322c0df841d03520c841f78cf480eb00f4011807500ee021429284a7110a19a44d38231028e186c75d82d5072a074c4d589a902de011a042c4a7110a269c4888eb10fea08d4318848307ae26444d78e6b135501de0118885004601d403b88128103027412340798a4a19a42c58f1119de032203bc4a9094e24844484075926a008e01180d500ea008c21d80790a0a00f4130852103c2327c33485c11b8204940408077011237b46f88820810301d403c82610a0a00f429086690b82370409285cf004610ec04280890e4620846f88a171c66020427784f10e3e202c51140898a0a148433485c11b8219cc2f285cf09da0502042cdc1024a078439c88c313de0614114809b077638ca03bc8c3104e3ac452e8df117d1008e03c80750a0a00f404285210cd219cc2e785e500ee01e403a802301120214282803d0a4219a42e784ad11b21f344588361149602747cc88f481131414042803d0a4219cc2f2807900ea008c044886d163a03ec12f823b1461022601e84ad0f9a23f445880fb1f4101de5188901047630d40c0825c804701e4011865111b1008e03a8079010a098401e85b70a0a148433985e50cd2173c2598505007a148433485cf0cce17240f08c9f0b6e006c01184ad02521b2c458823b149630d47da854d042216b40d281710b5216cc21480771f71021636d80798636021403c817b00ea141401e826103c2022421d813f011e327c6f681418a0a148433985e50cd2173c2db81e1193e006c11d8c351ba20972047c075010a098403c8089027e0784282803d011e209a09fc63f1d05022603a8079010a02240a081f104c20784282803d0112148433985e5193e04fc0458aeb190608ec50b413f8a0a00f404485210ce6179433485cf027e09820a0c26102820ebc13081e10a0a00f429086670b92008c33485cf0b16327c0bd80931d5e15ac5154141875e141401e85210cd219cc2f285cf027f16dc4338815047630d473c825d01fa196a044c26103c2141401e882714ee0224047c44514b902261d787390a0a00f453885210cd217041d48dc114862994223844103b63bdc1698347021a133c53d84b11de5021618d807500f202144098505007a148433485c104c23a447e18930810b0ebc03c881300f201d41308505007a148433485c10112021425583a9027d021603a8079010a00f413085050a42199c2e481e1004619a42c5817b108a2b2c2b58a8a811301e403a8261010a05ec044808e827f21b47e18af0811f141401e85210cce17240f080230ce6179433886430cd2162c4228acb157e03ec64181bf082e1074120856b07da16f2044c07500f20214282803d0a4219c432184ab10da2c7407d8f710b35021603c8813011101e66e78075011e01e40428505007a148433483490b9e026c5258a0a811f0214282803d0a4219a42e7807900ea0d2404d8a4b046a07ac2558a3080f3023c1068078811f01e41c98075010a141401e85210cd2199c2e485cf02f604fc0478a0a827f01e41c98505010a00f429086670b9219a42e7817b00ea) (q (ReplayFast.packedGroup 6 0xb4e1698022890710a44bc42d385a611fc1cec43b01250b4e06a84a5073a0b4c2d885250cd20b4c130839d0b82173c24e848318fe16dc6f681251fae12cc7f7449d8c3617045e2881510a2336c2238c6307e6215a169c49d0876098425e84ad11fa22c444f81e90a0a16dc2908447088219a432f83a908b2077c04988ed120a0b4c4bc83471e5112f61d7849d9dc609842568eb111cd120e1168eb1056626f221fc4a511610e7606a803d121612ac0cc8125094a16dc4d8419981aa10fc0ab819909362934420849d158e03ec241807f073a2af46728dbd07ca3c2a24ec0d502ae066424d895d0906126c0ab819900fe21041d7837b1565126e06a8157087e066424d848300fe12742538a7710da2c1c3b6851701f6248c67244b3847233e224ec1570332129c24d8e99160e21b472483af15e1126e06a839d875206640ab839d1d310fd600082368333127424d84fb0956120c21f8157094a23643af851707ea2afc1b9800107fa26040cc43f587ea30f224ec3af09370354255849b121612947588ab6893712944224497811608042238c8c890710fc011446d978a043222cc1df08af12ec67b443f82ae077c46c8fef045a10fc7eb444581aa242a21fc76b18b510de25684ab10f910b6267835f049910361e98952813f00ac04f43bb8066017a052c0dd0149023e0478e9c87473b0429c439d8e521a0a0f5c1ab0cf5079e0f381ea83f307e41434355806600dc1e5424387ae0e8a0abc35502ae347412141579c6613c40ab820d1052094c28b86e7040e05742b243958392382a1aac39d02ae00f429286730bca19c43218517072a0eec1fa84a906a90eee0ab839d007a149433985e50ce2190c28b8395095e0d564098f87081a0d521cec39d072a035427c83bb1ac510363ac88d687eb19cc2f286710c862b2c528875910890eee409823685b70dac7dc419985b606621cec81307390e8e2018db0873b035401e88d31d7a0dec1aa84a91d850e560ef8fb702ad0e3e2478f76870f100c6d6437b81163654715851e86ab3b343e84323851a3e1212dcc9d1f85055e011848f1c8e077c4e08f0702ae059a082c1a904b6041218dc0ef00bd0bf655c803b11d10bde074896081d703ac47e42e58a060e7208ac1151a3d0b6e08f8178818703ec061412d9a2209a2062c12d01890b5658f886f01f629e215cc20f1c2d0a6e12880ae8533100c6da40d58d6e035208cc37b1cfd035618d811901aa0472103c517106d07be0f8829883a72ca42538ad4828b17fc2124139988632b429d40b3816603b4077853c8233046457e81d2823304640a28d4103a5046608c81390752074c46c81391a1626041fe81ef04d614b464841ef82a6017a09cc29b11b208940e98d41027210e41ef820703de13f428b838e853723640e988490d5a0a5628b825305230924427426b80160ab47cb42478a06140458240798f6a01e2122c2451d523a4a122cea9164d08c617b8cfe845735ec7fd84ca840f3e5c103420383e2080c23e82da840f081c1c841ed83da241a10cc4a51631084602480d8840711f423f8aee83e307c41018af2841b1aa46d2420385260a5c56841f1852a0a5c55c416b8da205ac39341d383a6008a0f6c4a9165107ae5738293158d079e14a82971561074e1158cb0837f10ac7bd4181801e0ab20b8c3e107c60aba0b7cf9b04d505b60b6845908b6307a0b6cbf708ae30020a3c1c302e505061e8846c827f129459240eb894a23e2064c6390a4103165d082a707be3e0473e836f20320112055c2490a2e0f441fc85530e9a0cfc174846d011f003c05740898a2e154a042c38b1ee9020e26a819f03723eba040c5010a06298a03cc82f1aba0b94055801280ef140c781407582da375a020c51702aa36d425d8489086d008e011804100ea326a020c04101aa0104040802300ea267c03b880313ae03ec1308eb1137a0ea415389c90c7a146c4e84041804607cc011807513ae267c03b88030102277403c8083137a0bbc0bd80fb0e061c1401e85251b7a19a433886730b16186c32185e5083a105c131832101d606a40358bc90ad2155430585db0082266404e83551c960fd2041c3df1a1a07ca03cc08105de008c03a89d700ee200c4cf8261095a3ac44de80fb0e061c1401e85251b7a19a433886730b16190c2f2841d1916098c190806b07ca03ac0d48561197a01e404383a90cae272469b863d0136151a040c075004626c443d80771026020203bc02300ea326c03b408180ea008c7874077804601d401e8077075226f404089b107c6020c24b899904c2120c292840513c219a44e885010bd1020e01180751b9e148a040c02300ea01dc1d489bd095627744d282930906278465286690c36383420289d080ef01d401189c90a0600f428f86690c36199c4d28077137a392c1b38f3118c627744d8828d0ca209844cc8fb90586109c731407780ea008c4e489a513ae01dc4d88d1d113e12b42b889dc80ef140c01e851f0ce2190c33785fd069a3c2463383e513a2146c6da828d185e278203ac0750756020406a802300ee020c25480850f82224c43a8e491129021604188130101020e03a808300ee0204011808509060862042c03d0a42199c25486251ce2224c44a873706ce1fcc1f2848319262272041c08100ea008c04180770046129c2d78911135239244d34083910a) (ReplayFast.packedGroup 6 0x2fcc0db81b31886300215dc2cb063e00947ad422381460c245a08223019614ba111c2a9078a088a154c0a3060a2fec00c8bf505960c7c5ec806905de2ff420983530c1e17d4154427381460c145fd801917ea0b2c18f8bd900d20bbc19e8bfd08260d4c30582bb177d028e5ec80a317f601a4139833d05e909ce0518bfb17b200645fa8bad05fe0bac1c983a117ee2efc18f82cb04e60c1e2fb8fac85d70bfc023804905d6107c6a683c51e790bae024804705fe251c6a683d705d50bfe5ec80a317f601a417acbfd01c6104c17a81010172011a17ac59300ca05dc00c8bf50b2e17d45fe82a986a2263a0bbc0d117ed028e24080d107563332032c39300322fd42f88573131e2fdc1d0864917f900fe70183990afa17ec1394019975a00645c3803f063a03045ec403f8ca2034432c4019860e011c024827b1a3a0aa200ac021175a005401f84750146068c3968bf28007000c5ec8bbf01be2fec5d68e2109262ff4068841317f20bd467f400397f62fd40bb85550bce000c16582d117ee2ffc249855f01a230045fc84950f71000e5fd8bf502ee15542f382ff175a005401c8003070a15745fb8493090e03442e48bf9062a384c542882b07ce033c2b38bfc800705dc2ac856f00ca005400c800301210c765fd8065175a005418e839309262fdc2ae8bf50ca22f645fc8bbf05ea3eb4693803e8abb0c7c2f4449380ca2eb400a83a117fa2efc324806f0aea32f42b68177007e02445fa82ef070a331a18ecbfb00ca2eb400a849317ee03445fc82f5063a00fc2aa855d0bce18541ab865b1c4218e232dc41101a22fe45fd8bf51c260edc300863997fa104c5ec46019ad60d0457c840e89272fec5d68015063e124c5fa85e985fe0b2c300449397f60c7c5d6801517b22efc03780df0bd22fe417a860119fe33f41678411070a2ffc24983b48bd32eb45df806f17b22fec00a827b0c720b3c5ff848f0bd20ab42ac838519e118e613d8bfb063e2eb400a86010c720bbc7998bfc8c932eb41c98649177d196618184808ca309ec1c98bad0fd60ea41548b8717b20bbc6fc8bbf0ab215dc7d642fb975a030400a8347177e01bc06f8281072619442b78091070a0bec1778df919fe155420885e7076a1ecc5b38bf709163fea17dcbbf0502037c5d6865917ea0be417d8cfe8cb30e4c5df8e1517ee3f447de465185022eb406080610ab2165c6fc855b9b3e0bbc17dc41105af33347b98fbe85032eb47d68575197a0bec6fc40a585de2eb416b8303060a06f45fa8b870ab2156c2bb8599014a2f343288659050102965d6834700e21c240528ecb01ca2efa328cbad0ca203bc1e28b710cb30e4c32bcfad177d19465fb8bad17fa0ffe07183fe89032fdc1998b411fa20d8c5fe8481170e19160248c4b008d06f65d682ef060a37e45c340ff837a071c5f88bf300ce03fa240c41117b22eb40718061018204042cb857707ff2efc1cc8f7c86b32efc0378e0284ff2fec13f816502c6121c5fb85c906a22ff42678411063e2f9c5f8806b06b2184c308854b0b321e7c32882dd17dd09fe5fd848717ee2ffc16785c904fe0d441ff8bfc86a30e645df427f97f60c7c5ff82cf090209ec13f8bff00aa10445fd863f055e0bbc1ed8dd906a20c5c0ed8cf30c2201145ec80db0b3202e403481008c7f3d0c268448197fe10445fd82ad055210ec17783510c1e191401e8480890f18fc13c82ad05522b0478984871da519465d680ef177e2f645e680bb1b3d18fe5ec80d1177e2fd45fd8bf905e20c740348411175a037c67f8b8707d202e47048d9e8c7b30040d58bf08acf0d044a380ef17f2159c207416d80aa0c7c30785bd0346017c1a28c010cc205b40d582ef05ea2fbc5f88d7d170d18e603484130576164c6cf46319ee60bbc14f461f85de3332300c0650d8e00fa00cc2ff0031159e1db8e12873b2fc45ec8bf304da159a14fc39d053d16ae06085ab1f5917fe06f8bbe8bd30aac1778df91759177625d8f1881af035c0b48e768bb7050c0ab413d9e1a04f21e4ce71102507b60118a7d13c608ec51b41d386d2022c640413f83a62ca409f81ec83a707b46e781d2827f204c09f42e387f20f6c27284e10792154c29e80ed038e0b8a0b6c02d1a0d053e158816502ba05840b68bed17fe053c61245d98b4a2222287c22f124d10d628784348baf186c2e084968b931724464839d1536204c2e488c9153a0e7454d84f9189a129c54045c989522a7219fc06f1c010a2614482e91e660cfc29f45bd804a00bc192856282ab055406a843b021a1d2c5b588d882ab151c2de81551f7516f624485bd05420ea478a45bd8912196480145b99e3a337a2afc4671af50b9e03585430abe05ec1778048857715cc2f8839906560aec7014287850e0b9a0fbc1f718d512160ab82a708a505ae0b587bc886b1214293413d886a04f22d9c4f7189916be0ef8fb6889b37c40ab42c5858a2b0422645ad9ec60c5a2d4c87301162bda2d2c8e901161f4a2d0c2351e71166e387840f1b59154614b85508b0b12c422f4551856e141c6318b7b0c3e0f9431d85510a71137e1b3850709bd15c60688955063115ae05d8ce883eb07d46c64551896237fa2a6c2550c410b8e1ed8f9505c6017a2a3c49d0045148e09b836e89ab0dd4269c4071f3907660ec822f04dd12f62528c9a896710ec46c449d9fce))) (q (ReplayFast.packedGroup 6 0x13400c8bf900060c9c071802f004a00542b0403f80322fe404a8bf504ea000c5d68bcd0772261c2c185870aee181c6ba82ef05f22e1c0238049177e0d2416b80e4801b2eb404a8bf5003a000c00c8bf9001a2f3403880bb0772013c048400d812a2fd400180e300322fe45d68b41001a10441188b87007e019c5f880971bf500fe5df800d084610440268bad012a2fd400e801917f2000c19380e3005e01bc6388cb901720e4c1cc8bf7189e003c1418bba802b02545fa801917f2000c1938bad00ce2fc40b28bbf17fe01bc166803e801b02545fa801917f22eb45a0800d00b63d045df806f002a2e1c187805100ce2fc4297809783b6032c0224051975a01bc026801917f2000c19380e307ca00bc65c839307322fdc6da82c6801b00cc04a809700a202c4073800d170e013400c8bf900060c9c071802f008e01143108bbf02f60744010854317e1039e03380f701f22d345f840b1812e0254028884b0162019c07e8bf103be206a058c09501ba013400c8bf917ea2eb400e8003064e038c01785630ade02440378bbe801b013404a8bf500322fe4001832701c600bc5d6806105f20374006405197ea00645fc8bad0a3611940588e0f00da011c0284097812a025c7c49002812f026c00c8bf9012e0d7407382fb170d039e5a08d850147033429740978066013404a801917f2000c193802f175a0d8c1f1831901962efc6798f3500de2fc41da83931c0d013e6fa8986809b013c1c980a517ee313c0d183350016017c0268bcd01da2fcc0d481b701462fc2026c003009e2efc026801917f202545fa8275175a02ec1dc8097130e18142bf8d750b26156a052c3510005013e0278bbe8147131c600404f809e068c00c8bf9012a2fd413a8bad003a000c071802f00de33b41408b8700ca2fc40d28bef0146059c0c8811280cb041c0b08be7021601945f740a38992130c31e4095977e2eb400180a51f5a15dc2cb8095014601346cf841100322fe41408b87061a19b41b181db067218f2051c003177e02945d6806f00322fe419380e3005e32e47038061014502961c983991c2a2fda051cb8717e2076c3364095975a02e40609011170d01465c3801585f233f2006d0150ac1000e5fe801917f200bc5d6800317ee0094192800d002a2fec0788069059e2e1c2ff8bff02ca2fc45df806f00a22fcc62b8c010356381c15b84b880a300645fc802f039e03842da4015801a2ff400c8bf900062fdc13b8325004a00bc5d68b41066e10841b182ef002a2fd416685ff17fe13242618bf11802019c0d5856119c6180c65e854b05c237e424f8b871bfa064c0e78cad17e500565fe833708420d8c177801917f2000c5fb8325175a0c2c1868b8700c203046fc85590ade15dc2ff8cff177e0bec7d68397002a1c1c6fb400d97fa025405180a501e22e1c028800d0172011c02283c9012501461d7827e801b02940788b8717f601a404a85ff014600645fc800317ee09dc1928025005e00345e680ef00a20d1460080e717e205940a78bff1fe617d40b640e783560b9a028c03100d200645fc8277064a0094017805f034615a402885fb0b320af407f814f05ce2fc2006c0310136003402380491a9a10f40b88c61076a1c7c71e400d97f62eb45df806f00322fe4192802505de0c440068135028e039c62b8bf3073a16047088bee828f20d46038092801b0bbc04d8bfb00322fe413b8325004a00bc35c80d3001a3004073832d034606c40ba8bee801b2eb45df806f1682315c5f9858117de14c404981c305ba051c0c78ff51be2102400640e780322fe413b8025005e30040a780e717e103c65d680c10639029604a8bbf00322fe40018bf7064a2eb419b842106c60bbc1868b8700c2030417d80150136033c346409580322fe40018bf704ee0c945fa80f1057a063404a806717e2131c0a74095831a0cdc00c8bf900062fdc192827717ea05dc05285950aea2eb4012802f0bfe15840d18bbf00de02540d9803100be33140778bf3179a090466941b3831a0cdc5d6801917f2000c5fb832502ee2efc1b182ef170e0c6406082fb07c61a3400a418d80322fe40018bf704ee2fd40bb80a50c1a2fec034873e82ef2fd400c8bf900062fdc1928bad082210845fd806905e20d4c3068611197a16646fc8b8707d202e46cf8bbe81e300645fc800317ee09dc19285f30bea183c052841108422fec03482f106a502962f58bad003a00645fc80a50c622fea052c5eb05e20a7a051c00317ee00645fc8bad07263f541838bbe80cb06340b9400381460e84710834105820a0c0018b45090d000e6b5848b00ca0e841a082c10506028c71083b50a36400c207804701de2e1c3ba800280cb35ac1d083410582028c112848700c9028e1d0834108420d8c1608d6b0c020f544b5806589160ed200cc01900ca401c5fe401980322e1c5ec8bad01820c74052848080cb2f640718019170e2eb4060831d0666018406883930c922efc2ba85ab197a10440de83628033028c1828bfb17b203c45fe8413064201a4177801900ca33ea00cc01902ed03c600c900717ed03760108bbe80332f64051830517f60bbc00c8bf504462f3401580dd05760bac1548273006e068c02f80f117e606cc0d48e1117e10bae5ec8223179a037401582a904e6028c1828bfb05de00645fa80371bb60aec0d1805f01e2) (q (ReplayFast.packedGroup 6 0x123c1e4801080c30b0c007405b80c2136402d406184c23944030897f180e016a030c061011200f44c140899fc2018635b805b130601844ad84ab0bb625f2030c6e91282260c03085010a42199c312801504c2008c215894f0a2e094c044804d096225e44b783fd0ac9022637481c91c1608e43598e9b12de0f946e9406180c238ba03ec2550e01018602d8d1d1025016e1c18880801f07fc0078a2d13ee0184514847d01aa24b4247807d1302270402d87190b6e26541fe805e80fb01f41da406183fe1c647cf400f83fe12340078d9d1451003e02d80d5191e24b44ca8dc10b7e323c4ca80d5125a01f41d6800e80b7016c0928061115612a4515406183fe01f47388157145a12347c7405b80b601f400a880f011604940448a2d00c211dc03e801503fe114c1468d930a223d92030c125101e022451681ff0592203c0928089145a07fc24881ff1e6e0182044c07d002a035401e837b125901f61d88a2d03fe27dc06a892d00fa26542828089145211f428f86690b823a94226408981aa0824496407d83fe01f476481ff180e110a03ec3b1145a01fc0ff89f71452123c1d48a1b058a10ca038c37b0029018651489f7075a306c50d8ac10865016e06a892c802307747bb400f943600541b38ef1085628aa006c3f91b6a0f4400783af01aa3e6405d83f90e6e02c4054800d09c201f2007c00f16fe1e52007c03b07f214fc02d855309d63fac076800f1a3607140d180891ae2321c1d78d690cba0f441e382131d9e03547cc8411076e02bc1108235004604fc39b87991d3a07bc00880710ea2061c05e8095004201845f580ab182902f65ee8beb170502be2a984eb1fd60f440658e52801f0fe429f855309d63fac07683d1078e3e64057800f0e6e3a7205dc3f907a20ccc19c8628801b0fe429e800d01da0eea058c3f90e6e0502055c0e906560e643c583f080b7016c05583f90162093429f40b18162016c055824d04d902c62638f9880b702ac1fc83d100b63e64199835b0cc61d32055c3f907a202ac05e80b1078e02ec1998f98819300f409f40bb817a2dfc05d83d105c6317205dc3d107f202ac05883c7045a0ba400780af02de1fb2058c4eb07020a6c29e40ab845a0fe41e88feb07960e8c1bf8c410601014e029859b1ba90296177849a811f142c0e9407d87f20d7c0a0807d01da14fc297853d09d60f1c6c28db5039a131c26180db01562dfc01d82af012610441d980a5004604fc0f7823702f602d40cd8125011e263423d8de515e5023e6138c17020a2f9203ec08f00f902961af81df1f3609b201dc48f0075025e55782b7161502565cd8b9d08ba2e22038cc0318561174614403b80760f4423c809100e20f1c1fb83fb1f2a33cc2108eea80e339a4038409186ea09f2038c03b07a211e47998e9d084901a6439886105b2211a01dc47909f2123c01d844f08a613c427483af1a2d00ee2478479024a05840ad814307660124038852d07560ebc0348f0700ca0354268835f08f23a7c2088003007602e426b809104ae2704019803d027e3fec02f845b177a2f846078103183100ee1be8095012e00ec01e83bd1765025e5ed8b8b01822eba01dc1ad021e00ec5c88b81172e2e545bb806701c60c9c54683990caa11543ef403b85fa025c01d817f12c6022c5d8409791a2237c44482931bc90256048803d10e6218442387d305b22e54604817f182102466058c1317321abc6bc81ad043901c6247816109a213e46fd4069923e123c21084d103b6132c1a28ca7083e035423c84f9080214bc0348cf3032a00cc067823680d31e54356815702b101962dc817280a3077c13684cd04a2071c2998564809f39c42ed404d84a6133c2a68dc4808f13bc2258390807f0f8c11a804301ae067a00cc50101921182008c0110291005600a88e115d638c425383c9156100562548aea801b0fe42a981c70a79000e5ec8bad0006038c0068bfb01e201a42098b8700320bbc02380b90202165c2bb801506b22fda00ac00301c600345fd841300d203c45c3801517ea00641778047017204042cb857700922eb413c82ab177e3eb41c98c071581006606e8bbf007e2fc45d6806f002a2fd400680f1170e000c5fd841300d200645fc832701c60d5c30786130c2215dc30b85991f5a380c080839317ee02e46948ac11c220d0c22a8c01093e12d201fcbad00de00545fa8003001a2fec209806900322fe419380e3005e07ac60083570c1e15dc7d68e0307261d045fb4015801a03c45c3800317f6104c034801917f20c9c071802f175a09d4178801505a20b2c5ff8bf702ca2efc5f8802103d630042af86490afa185462a401581aa0074146806906a6183c30885ed0b320a74080808b01720fa44a7400d812a2fd400180e300322fe45d6800d002a2e1c17c8df9046215641f385770cad0056026800301c600645fc8bad007e2fdc00a85bd0aee0ffa01fc03f009a00645fc809517ea09d45d6801d00060c9c0178b4100a20e4c3248bbf08d2008403780051c0e2fc40ea8064801b00fc006804d00322fe404a8bf504ea2eb4001832701c601c45c3809117ee00542de804f0bea180c16f8293014a3f52048c01917f20c9c5d68b4100a20e4c3248bbf0aea0bdc30184110c3e0b7a038c27505f237e479d82de80a3313c141800f00a20c3c29780cb177501463228ccc809f) (ReplayFast.packedGroup 6 0x2c2b040a38016150a046c48f083101a657c8db480cb14dc0a2406184a23f5a01ac03501522a8a02ac8651382048201ac0350125010e47984a9162900d604a88cb09522a82017c035018a00ba01ac5210cd2170466d880d1d62283a017c03d0a4219a42e08cdb1446129c501402d880e10240eb402b80c2016a014c3370635009e01d82448017002c25280270cd2010a013c0d50b9e0152005c00b005209640118027005600b406a80430cd219cc2e786530bca00d41e180650472015401784b1094e0974113871103920132032c0350786010c33486530b9e0354005802904b2008c02a8797005f00bc016808c806b010c33485cf01aa028c0138f9e8053002c0348029007a00d40638e6f0dfd00d60058069006a12747bc80cc8053002c01e8035017a002c04a80f11fb2123c014802d00ca012429a8b8e80cb00d47ec80bd0672123c783800b012a02bc017802d05460bb40328c0c81e3123c005802f005200f40ab8e2d060619b45cf40cd9d660f0a057c0c7006a02bc27c8c69001600bc014802d091e025405e8f07019a01945c78ba91819033601e800a815f002c01a849d00d202ba063c00b00fe01a401a8f791b660f0a057cc390dfd01a601a80690cd2173c06a80a30b9e129402a40a39c4e1bb2034c0d50cd2173c0348653005e00b470f8f79096201541e1808d8856128a008c03b002101a62e785c1005600b406a80691c4a023436a406981aa002c017802d0dae1bdc6e08125091e38b405e89c1007a055c0908303181901561308e250e4100d602180350cd1010e0058037807a149201ac5cf01aa015200cc2371965002e00c83b1006e03540218035001600ac017802900d21b9436c868100b6028c1b480fb0d4101a603480370032010c00583ad015e022c3ce80f6815f1d9c00a872f018e18ac69c4069808600d4015802f0d2e1a4469786350baa389434340558db2389438540438086006401a800b01aa003434086d900b634e407d85910b1e191c2f1825f04720152021c043001a003c00c83b1003201a4021800b0e161c4c69c808b0b1a187464a83ad0e2901a602180350d0d010e00c8035008603543408e250ba231b40348691015e1a146e080cd075a1a52066c1250c3a0d9c7a58c63084e110414684510d3902be71285d10c3a006401a802b005a0eb4727869518c6111c6b0869c80d30ec400c404380320ec4021802b00520354006805b1a8e0052021c043003200ac0168d390b12333c113823900d1028e06a86e080d334e42c8864700ab083c71a4043803200d4005802b00521a2c06a86d91c4a174c2c786f107621cba01bc3b3003300d4353800b0e7a00643d08d390b12333c02a8724806b00d401b86cf1b9e1d8425387ba806f00dc01ac043006a01a4015802d179d01a628681388087143401a8139008600a40168b8a808713dc06580a2806b00bc014802d006a16840218069171a0ddc71a8fab16da2bfa034cf1f0086168401a84f700d217bc28685b31c6a02bc1434069808616847328ece8087168401a85b31e7a00a40178b94806b08d427b8dcb01aa010c01a8d1d019a01a4255875680d300ac01780691a5d0336255875280d301a425586de80d318d42ea8e2509561c4201ac0d5005600bc01a871b0f221bb471285d31a3a18cc697876e806b00d40218d1d027a1434015802f005a3c840bc8bd0806b033411a8d588017002c1d9800b003300d401d87ae8017002c03480f10e4a00bc015800b00d203c43cd80190ef234bc31a85d500ab389402a401980d2002c078879b005e006461883a90f150066005806901e2081437a86350baa0062078c0d501e103de38b8c891c4903c60158029075a0ec407886e50ef61d1c3b383670e2e38942e885d30c3a163c77c8f310de21e443ab850f0d2d03c61d883ad018e18d42ea80f11c4a03da078c0c70c5e189c30e86e30dba1b841b583e71df2374c07886ec81ef031c31786270c3a1c4c38a870d06d20f9c77c8dd30e3603c621a83c2818f00ac0178d2f18621d92034c00b0f421e341d6877f06d600ac01780d50782016c31a85d51c4a003a02ac0d50de900de25487ba80333894392400b805600a406a800b0dea1c9471285d30b1e006435386f10ef2146c01b84fb07a631743674037895a1ebc25782a70ec1006600c87af006b12943dd4019845e0442005c00b01aa1434293848d1d020982005c0190bc200d4286802b00520ec401b8e250e26022c3788c7b001500de01580290ba6163c25686f11abe1dba01ac50d095a357c34e40198a1a13dc0138c69003200d433e4019876200ac0148037018e00642c640378a1a009c04586b5006b08b409640198c3a31b463f81fd09ba0e2437d82670d69002e1d68713192a1c52004c77500d220e44238869069a3082003c83116d2123c07882ef00aa00dc0058007006a00240198393041635842ee811717862f546058c23183a2eac0b5867704ee0c942ba857b0afa180c30b85fb05c212dc15f84a1003103c65b4820c81df2ccc2974045877e0112076c3750a361bcc1e640e78f2a017c29d81bb099d02de20280b681cb336c00740dd8ad63d1206dc07f0a49035e64c804c817b123c65340bb87aa1352058c3d509a502be0768d6e80f30f5403c40ab81160da404e86091f961e4a054c91f012502560a183c902ad022621584de8023)))) (q (q (ReplayFast.packedGroup 6 0x129442f829910ad01a602c8069009e023a034c08f046a036c33886430cd218b402880d5033a373c41880b104aa01a474d83e508123ab420a80b51d32032c50381e30179032e17984a715e2343c58a40bd80fe2acc5668acf15f6377a05ac0db0cce12ac2528769156e098455f8a0b0852032a058c08f01aa08d40ce8253004e076c2b2408f801e036c334808f0c361704013800711b21b6c4718139016202d425288b10d9a336c223854f1c1a0434476824311e902d603f86c3115a240405a85cb097608e41ca804c816b078c06d866700fe23fc2158ddf01960da4475824311e502c606d86730bca19a42e0807f00a2147425684a91462336c0c281891816301426283b4811f03540038ed680bf003c025405180a2016404782530492009c689803b01aa08d40ce805e811f023c356820c80a3016406a803b01621ab402840b180b2023e1298027052101467448199024a036c33485c100fe02f2013c50d0a2e0164289813f01ba014c028800d0a2a2b6c05884ff09c2009c07280f9187e02d4045808f190212f2047c9df1612023c58b40f98a1a145c02c80dd0239039602c80d51c51009e028851700b2009a06ec03b00a1009e28680268163014401d850d1cea019628b8059801e008a029c42908562c9a028c50d0a2a0ed2016c9e3161616a46c8400f801e02540078007091e00b2015c48f00a1003e7f3802b045a003c06a88f1033a3ecc19c8f9b1fad00b60c580508057077c136802b0b5e1274016877701aa003c01e818b0a3e19a42e08239049e094402980e5024a20cc0cc402d9ef2003c236818b1e9d003e244847703be00b47db80d50056077c24e877704da08e40298059001e28844cb8811145e36cc6f0837b0cd219c4509862d0c8603741d48a1c80b3035401581df093a1ddc6ea826d0472014c02c81df04da09441618125033218843b98edc80a7246c4bb87e7125e07a404e8cd4805b077c13784d904da14b4216853300c900ae05884090056362c3ca80b10056362c01680fd0806014c70f849d0f46003407c8b010a3e19bc22c80930bfa146c76e8323163503f623b84cc81f302c420180531c3e12743d1851f0ce2190c0158d8b005a0f9420a8347099d00ae7f380b108060f94029800d01aa03e40cc803d024a03f4133849d0f4600ac28f86711fae190c29b8557082903f607c805311b103e605883d51fce014c203840901fa09ac06a86a301f103f606a822d033a394c3ca8f9b0a75039666d8e83132d02c607e80e50162014c6d6849d007a04042708c6901fd040607e80e5016236b424e80530a7a14e408084bf0d763e6a080c03d01ff066409285b7126a2772058c3d518ba0d5405840fd81ca36b424e805301aa1bbc07e83d518ba02c627284e101623fe207ecdad093a014c06a8e9881cb014c46c8dad01ca312405883d7045e062c7298ff881cb014c46c80fd01ca12c429f853909d602c412640fd81aa36b40298e1701f300f476b81f30f9a096c47140e59b6a0f546d6849d00a6035404d86370eee00f428f86690b9e3b5c0f985b703c2024c07284a9030a08a451840e5920223ac03b88fe80a7014c006851d076a13e41c386790d1e094407c80e507aa143c34484311a7503e628a8f67079e0e9469082850231039628a84f901aa07e41804053812a014a065c5070ef902f666d82011bda129c07c4055891e0152059c4cd0a763d3429c40ad81ca016a053c51704aa087a03ecdc500fa133a048c51700fe0262046c58f0c861732044cd1d001101e6147804b0d6e297a025c095000e008a00cc007004604fc00c88a10952278a00cc0d5000e008c78384f90096006414684531d4204942138089011a37042df80911de20da475f807911ed02461468453024a37042df8ea1084e012c78384a901aa001c01184f91de212bc1b48ad7163201e603c83f518f9023606a8ee88113012c00c828d1d42109c229812501aa001c0118ee90a1207846e085bf011212a4778836711dd022658583670a91012e004800700463bfa00cc509000e008c02581e1003202242548a7d161628dc1b3808d18c5022647780891211006602581e11b2614240038023003210140488909037e23da048c0070046012c0f08d930032101428484a914fa28dc58c83691c1a02361f586190c46177c66785c709da370200cc009000e008c00c404b81aa001c0118ee8803316a425485a4800f358401d8007076a0026004808d00760e3a004c48f0012023402480cf0076024404680ad06c6083400489170196029c31f400981aa014c00c83b1011a3e4404880ad05d200ec1b1804b017a02cc00440bd82c2055a056c4bf0201029e38f805301aa33cc05382368123123c28680530a2e008c2748f931d7d014e07e82a7091e014c274844f007605847bb405380a6001c0c583f280a703f42478091054e3f34152803b00a602f41e98cb3081a344407f8bbb015a075c7bb40bd817a094401d805900a6123c02f879502031f1426540bd81fa00ec15380bc80a7362c0294091854a0a9c01d84ef06e602441bc844f00a620b207fcea304ca0a2207ecfd9097e09347e680c501fa00ec05ec53d1ee602f207ec4e91d41016602c805d049e130479f40f993fe0dec404400b801633b2070c00b01c103de0058ba481e3002c2dd400580160012066c00b0a89031e0058540815f) (q (ReplayFast.packedGroup 6 0xdc400240119f46039a005c0210046002c00880210431008e1d9800a804300541d7800a802300ec58b400b8d6e00440058a6f0022035449f881f1d6201e4536803d094e12945248a6b091e0ea4764848501020494017400b80162c4c008804b1265002e0058021144612a440988a88043002c51184a51441002e06a800b0fc625ec00880910045002e0f1800b024a336c2e286430042218407d85c3047208ec4e98fc91d35008666d85c70ce6004406d80228017002c00fcb11163212a402a88f6803b204c004400b8332002c6f880148017002c048801500161a6442d84ad0f960ea40ed8853006a0104026885d002f12c4241400b8022002c16989cc8023003c00886b71621004600786b700223bd2005c20b0045000e0058049099a007c001800b009214a4273852b09ee13ec267816308423f441da815f19623d5c00e8021060a036400b8b3c804313ec27c82ad00d60e4c294826b0016012426781630a5600840698029034602dc0368b5d166e2d541948b388043002c29483190092011470e81c1081500760058049099e13e4271852b09ee13940118025051600740104025809213e429584f7060a00860d0811c803f000c024852909f21384273852b09ee13ec0478e21200e014c210831304de00840af821b0046007a010c0530a520c4c27c84f709f6024c00fc1f116a1000e0058049099a058c59e8025014a00740af805300920e9c03b80b900d6002c294852b16ba2cdc5ac8b5101de000c59c81ab004203a4197801f00de042403380f7015e03342b78cb680ef009400e84e709c2057c10d85290a56008c5a880ef088e01da052c16302be14a429580d9002f012429581a100d6005c595406b80922d2a00bc00b0092005c0d581a7168d005e27c84f7002e0bbc0528130804b002c02484ce803b13e427d9012801701ac29484f909f6014c00e8b5b09862d5c0058b5316ea119c2af8b511aae0e841898b5903ce104c59c400b96ae13dc02984fb004a0ed41c98b3700160b2c5a8400b8a5213e429584fb055a09c40b1815f01de2cf40018b3900360424037800a803b01ac27b80530a5213e429584fb003a2d4c16682cf16a22d5c1da82af01de0e4c59c8b3705de02cc7d68d271bf1007603584f700a601245a585290a5613ec1a1866516a20b445ab808f076a03bc5ac839316722cdc1b1801d00ce038c010806f1f5a0bbc2ba857b0aee32f42a58df916560c145aa81cf04ea0c9c5a780cd035e041c62d8b4880d713e427b84fb00d6130c1b0805316b60abc5a8803d03e101ae024852909a201ac5a984671ad61092035c04900a62d2c5ab806b082214a427c84fb004a0c7c1658b51055e0ab41778425167209ec1ab83170c16315c0708b4e811f13dc27d83a1076901de27c84f709f6403c5794049809202c45ab8077015201241a18d29017a023c0294049817a02a40ed84c701822d8c0b080490169030605480bd098e014c1678b5681530574060807702ca08ac06080a900a613e427b80bd0e8a076c09f847f11fd03060b284e309c2057423740b396a20c3459540a982c202a40b2815d01621384271847309ee2d6c2638745019102c60ae816500ee138c2708e371ff502a65ab80a9016205ec024c0770a52012405980d10cca0c4a059cb5302ca014c1678b5a816314a427c84fb165e02c459682af0d620c5a058c05305a2059459840a989f213ec2948077007205ec05480b3018202c405a8571055e14ac27b8b5103de03640cc40b588ee014c29484f909f62d8c16880b516bd02c623b805300ee13e427184e109ee13ec06580b116be05741da847308d6080a065c1b900ee1d3c62740c1816600e403b852909f214ac27b84fb02ca2d942b882af16c207bc1088198816702cc05ec16516b502d61578181085e16b2059c053059a11dc15880390a5213e427184e10a5613f40588b3f02ba11cc5a18b3501b22cec22d80c1198102c60dc84fb085e05ca054cb3d03062d22049c03d16b5023e1688b5080ef077c03b81db09ee13e408e4077804605742738f568017037c0054053815201dc049800700b2014a03bc055012501c61f18d35054e04ec1b740538b4601542cf405180a21adc21d8093052e0354130801510e60e3451b402d805a014600a86b715ed00b635b805101aa098421d8015164229f443989e301f63f0c01685d70b7e177c12f82390b961a3c09f8b1900a608ca028c0d504c200540138c8f164229f443980fb0bae177c403401581aa016406d86690b82186c038801500a201dc24b826080ef1294038405180d20054038843b00b2036c334861b011e009c25284ab10e221140498f490aa20cc419d8856802b01c40348743001e014403c8015007a009c04c4071807a01a406a805f00ee2134038896880ef017c06a806900b2036c0598667011e02d434f886b1dbe3a2c280842b03b6013404980b1096201dc19d8854816b0144034805f004e3ac402d40b38d060982058c0d50fce216c1b48fb91021023e04785dd00b1023e0348051001e009c02c803d01b619cc2f2808f00b601c4411886d0d3e3a2c2e584bb01ad01c60078051004e01c4758809900f1016e00780d5007a016c3f380991285023e06a890b007a01440078027011e005403c809900d2009c34984bb091202ca047c05901b619a430d803d012601a47a48e4b06f6) (ReplayFast.packedGroup 6 0xc8c3d3401b8036057400d801500b208947ba815302be081c419401b80b2006c7ba85170435006e11280148027407c02c40118052004c254803d0072016406d86690b9e170400780d50006007c0088943007e22fa008c01f00a6004c01e800300ca00e400a802f0542016406d866f0c7619a42e785c100fe082c06a80110d86220c35f8f7519b6078c35e80750036043447f85010856377c1b28073004610e408381330b3a169c0638deb056a118a00fc03d000600444564013807a000c01c80131b9e2402009c03d00061eac06a8261003e0f9400a805901b619a42e78a31021a2c8c012800b0806004c58382390089009601e8003001e29dc06a826100a62c74518805901b619a42e08cdb024e04ac00f83e508361eac3d486730bca19c432185cf00fe082c20b84150312061407a834b04ba34f4418823d0142027c583836d0049007e00a83a9003e00f40018039160e12a46e788ea803f01641c98041000600f40238b23163603544c28503002a016406d86690c5a199c01a800b18620dac25484991f72007a01ac01500b200e401782a1000600f43d38f75164603544c2806501b619a42e783751c2e010c517809b006a402447f4047805e014c0328039002a0a3402c80db0cde17f403f83e1185a0d1c02b85f8808b016406d86670c4a19bc31d807f00a60adc1cd814b042900be0178015200600e400a83e11f2e193427984eb00b230dc0a88217195a048a017c039002a0f847cb8523024a00f4001805901b619a42e080d5005d00f604480148073003c02580151a3a236201bc0d500060494017c24b19b63b5a014c3af00290096172841b01e1005e28c8a3080273f0404d8046800b036c33386250cde18ec03f820b056e324c22f8463073e06d40a68579067d000e255800500063912002c445000a000c16981990e62036a002c0050023347400a400380a611142a380db0cd2173c2e0807f000a004c2528003007e287c1d4864f142e0a5c2244003802e12940098011088a151c06d86690b82001421d838b102a1a9442b8cdb024a07d480f84390005005e01480b9094a004c0088547000a1e240124013894a004c2a380db0cd2186c0298e4b002211142e0807f000a005c66d802e802f004c2a38005024a373c02980050d4a076c80f804d002e21c2017ca17005e146c1468448805f193c40a40138022151c03f843b005e129400989ef0a2e003404c81fe805f151c06d86690b82111466d81e30172140c00883d50cce0014220854906ca3e54012c08503b6081c3ca804c80270f540128004802311142a380db0cd21704333800b0022336c0178441002500be222854701b619a42e080110b9e001401f861b00a6002c7a48015005e151c22280db0cd2173c04e8d3d02d2151c00283a901b619a42e0844519b604947f78037094a0ebc0488b02805f129442883a910ad0046002854700fe036c33780110752014c31d8225005e12943918a1f0a06076c80f8a35009a10a415b8584805f00142a3807f01b619a4222801107be0494224828d1cfa065c01040118a8e036c334861b00a6002c7a48010800b003c00240138a060b6a002c0d5000a08dc00a84ab056600e2002c71d095a10fc21d854709660a54256801500a605541c2851701aa036c337863b0cce01fc01e85c101d612943b18ed70d92140421481e319b6338409781291f720d940398225008a3dd4009802f014e013c1db80bb19e60134258897908be0ad4002404f80a6002c079883111d900f633480db0a8d00e61698199024a036c33485c1095a3f9421b402987520052008c4a5142d000612287b100020f6c1d7802706c2344c0084001963e013c0008375007221bc1ea80d5131200f453c8021046e28cc0148ce1011a1712000c03910de0f5401e80d513122bcc0458021046e00045848d971465013e005803d163e03544c48a33009e21bc16a87ef15e60ea45848d891f89013e5938dcf1db5012601380aa807b0474593802501aa262451981e3007a2c240298049004e144c1e983d9027e002c1ee8b1e809308b43d8804900ba09a2024c7b103ba01842b2403d8f620fca01cc03d046a0472014c86f01162bcc01483af163d00a6437808b15e6021c0bd80fb005217142e0858f0c86177c12f8263035200e40058f451e0100e63d68f01082e107402983e507de0fb41a6834f02f900a6437804901162bcc07d8a3319b604940148647082e0f9470b809b018634fc78589de805328cc1ba85e50b22097c1318239047607244ef85170072066c0148ffd1b8900e61e980390fca03b2024c86f01162bcc07d800b1466027466d812507522c247e283e706d618d46dc85e50baa00e41318f1b1a79011e1eb80ed019d00de39d891f14ce035449e803700b2036c33485c1008e06640928048808f011c39d404999b6279a023c067018a00de02480370cd2173c2e080d5127a299c399804714c212b402788ba808f00541f1844d008e01c2024ca4714ce12ac257804914c100de01b8a6680cf0054533404f93ce00fe66d8125007d012602788ba8007000c72c4045800607da021c003022900f60018dca806b000c041402f8006046a014c003023d00960018c5c8047000c27a4021800614ba00fcd1d1159002e35b801f001601a404480211a3a010a010c01f001601a468e8089095a23d425288f2800b))) (q (ReplayFast.packedGroup 4 0x3400580d504c20014439804915ed003e0078003000a21cc0008259082200b407d8a3713c607b4061825f013602742f1800b0c860ae2007c00301aa0984002887300020964208802d075203ec51b87bd04a6003c11c82551a7e091404d809d0c42002c05d8e170a6e01f2007c0030a2e172c74d853b027e0f9425880031616141c00084170c82192c02980971bfd001600180050f7a003c02a8f9f0023123c00c400f8006000425689091b9e0912002c1d900063afc001850f1b9e0472001c015002200140cc83df0006003c06a82370041001602c805f0006036c33485c1006d000e00a83af002200140cc814300b2036c33480030a2e1704092805b19b6005a002c01b002a0ebc00880590752004c0a1812501b619a42e0805302f603540018225003e3dd404d8471000a1f9c66d8810800b000c12380d501b619a42e080ad0ce6179433886430b1601fc011802519b607ec50e8a2f09b613740f28004804b003c001801101aa1bac4a18e3f125e098c6de841d1a6e018c0d4823f0696028a011c00f01aa000c1008e3b1285007e0098137002a006c61b8059044a01ec0e5401b80b2004c0a1812501b619a42e0801101aa000c01980310d3e1bbc05f8200802700541ef809500b2036c33785fd00fe0ea402980030026006c7cb878500ae) (q (ReplayFast.packedGroup 3 0x5c0048fd90a1e009c25f800b1ff1000e00a80030022003a00ac0550001002e00e802701aa008400f8d9101560054201800a8007043422b81db09160014254801a8003129400180008043000c2ec401f80061f4a00ec00311d1006e00186d08033000c45940178006228200ac00311dd004e0018888801b000c75f4005800600140068a7d0f7a00aa002c0030002003453e800500a2000c08e85b10489003e001811c801b000c006800f00762c82007c003146e0354130800510e603ec0078af70b52009c7d287ef1b2e17040058b0b0bbe100c402400f801a001400e400d800600047728003146e003c59083af0006) (ReplayFast.packedGroup 1 0x18c8f000a00040018055000d000e35b800501aa005400184a90025000e00a8003031612a4007800d0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22503 : (runProg 6 (evenMask 217) (s22503,get4 s22503 0) p22503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h84 h93 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u68 Z581 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z587 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z590 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z592 68) 76) 108)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22503 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4961,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5533 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2437 127),(R (R Z7596 u28 28) u92 92),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3661⟩,⟨⟨Z446,Z5201,Z446,Z446⟩,⟨(R u65 Z1698 65),(R Z5654 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2692 u20 20) u56 56),Z4059⟩,⟨⟨(R Z780 u12 12),(R Z5299 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u54 Z1940 54),Z5796,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z3020 57),Z4351⟩,⟨⟨(R u54 Z1080 54),(R Z5399 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2128 121),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443,Z4597⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4984,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1461,(R Z5560 u93 93),Z1461,Z1461⟩,⟨(R u108 Z2485 108),(R (R Z7754 u28 28) u92 92),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3713⟩,⟨⟨Z618,Z5220,Z618,Z618⟩,⟨Z1743,(R (R Z5683 u100 100) u117 117),Z1743,Z1743⟩,Z2738,Z4103⟩,⟨⟨(R u65 Z856 65),(R Z5327 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z5848 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R Z1128 u118 118),(R Z5444 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2220 108),(R Z7056 u74 74),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3491,Z4667⟩⟩,⟨⟨⟨Z270,Z5006,Z270,Z270⟩,⟨Z1558,(R Z5592 u100 100),Z1558,Z1558⟩,(R u54 Z2567 54),Z3760⟩,⟨⟨Z663,Z5242,Z663,Z663⟩,⟨(R (R Z1813 u67 67) u100 100),Z5723,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u127 (R u120 Z2860 120) 127),Z4231⟩,⟨⟨(R u84 Z901 84),Z5345,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2021 71),(R (R Z6410 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3317,(R Z4473 u100 100)⟩,⟨⟨(R u71 Z1169 71),Z5473,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7227 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3564,Z4922⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5034,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5619,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2635,Z3837⟩,⟨⟨(R u7 Z713 7),Z5270,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1894,Z5763,Z1894,Z1894⟩,(R u121 Z2949 121),Z4275⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),(R Z5369 u117 117),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u120 Z2070 120),Z6622,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3384,Z4547⟩,⟨⟨(R u57 Z1239 57),(R Z5499 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2393 126),(R (R (R Z7446 u28 28) u80 80) u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3616,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4968 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1340 u74 74) u92 92),(R Z5537 u93 93),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨(R u127 Z2443 127),(R (R Z7646 u28 28) u92 92),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3680⟩,⟨⟨Z458,Z5206,Z458,Z458⟩,⟨(R u65 Z1704 65),(R Z5658 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u84 Z2699 84) 120),(R Z4068 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5308 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1959,Z5805,Z1959,Z1959⟩,(R u57 Z3033 57),Z4364⟩,⟨⟨(R u54 Z1089 54),Z5406,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6963,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3451,(R Z4608 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4989,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5567 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7800,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩,⟨⟨Z629,(R Z5227 u93 93),Z629,Z629⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5694 u100 100) u117 117),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R u62 (R u54 Z2781 54) 62),Z4192⟩,⟨⟨Z873,(R Z5331 u93 93),Z873,Z873⟩,⟨(R u7 Z1993 7),(R Z5864 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3205 126),Z4427⟩,⟨⟨(R u7 Z1137 7),Z5455,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R (R (R Z7072 u28 28) u74 74) u80 80) u92 92),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3500,(R Z4677 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z5013,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1584,Z5600,Z1584,Z1584⟩,(R Z2584 u58 58),Z3776⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5249 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1817 u67 67),Z5733,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u120 Z2923 120),(R Z4237 u117 117)⟩,⟨⟨(R Z915 u66 66),Z5350,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z2032,(R (R Z6454 u28 28) u92 92),Z2032,Z2032⟩,Z3323,(R Z4484 u100 100)⟩,⟨⟨Z1182,(R Z5477 u117 117),Z1182,Z1182⟩,⟨(R Z2344 u125 125),(R Z7301 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3572,Z4927⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5040,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5625,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,Z2647,Z3859⟩,⟨⟨(R u7 Z723 7),Z5275,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1920 u117 117),Z5769,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2955 121),Z4288⟩,⟨⟨Z1023,Z5376,Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6889 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390,Z4560⟩,⟨⟨(R u57 Z1248 57),(R Z5513 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2403,(R (R Z7502 u28 28) u92 92),Z2403,Z2403⟩,Z3632,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4973 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),(R Z5544 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,(R (R Z7691 u28 28) u92 92),Z2454,Z2454⟩,Z3692⟩,⟨⟨(R Z462 u12 12),Z5211,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1720,(R Z5665 u100 100),Z1720,Z1720⟩,(R u84 Z2707 84),Z4083⟩,⟨⟨(R u1 Z825 1),Z5316,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1968,(R Z5819 u117 117),Z1968,Z1968⟩,(R u121 Z3048 121),(R Z4379 u93 93)⟩,⟨⟨Z1108,(R Z5420 u93 93),Z1108,Z1108⟩,⟨(R Z2187 u74 74),(R (R Z6982 u28 28) u92 92),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3458,Z4627⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4995 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 Z1544 126),(R (R Z5573 u93 93) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2535 121),Z3738⟩,⟨⟨Z647,(R (R Z5231 u93 93) u117 117),Z647,Z647⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,Z2825,(R Z4208 u100 100)⟩,⟨⟨(R Z885 u20 20),(R Z5335 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1998,Z6094,Z1998,Z1998⟩,(R u127 Z3254 127),Z4432⟩,⟨⟨(R u7 Z1145 7),(R Z5460 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R (R Z7118 u28 28) u74 74) u92 92),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3519,Z4688⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5017 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u127 Z1589 127),(R Z5604 u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2611 u118 118),Z3795⟩,⟨⟨(R (R Z700 u74 74) u80 80),(R Z5256 u100 100),(R (R Z700 u74 74) u80 80),(R (R Z700 u74 74) u80 80)⟩,⟨Z1830,Z5741,Z1830,Z1830⟩,(R (R u120 (R Z2930 u118 118) 120) u128 128),Z4248⟩,⟨⟨(R u84 Z945 84),(R Z5357 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2051 u56 56),(R (R Z6538 u28 28) u92 92),(R Z2051 u56 56),(R Z2051 u56 56)⟩,Z3339,(R (R Z4500 u100 100) u117 117)⟩,⟨⟨(R u84 Z1209 84),(R Z5484 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2377 126),Z7337,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3593,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5047 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,(R Z5634 u117 117),Z1659,Z1659⟩,Z2662,Z3863⟩,⟨⟨(R u71 Z751 71),Z5285,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,(R Z5775 u117 117),Z1925,Z1925⟩,(R u121 Z2962 121),Z4295⟩,⟨⟨Z1046,Z5384,Z1046,Z1046⟩,⟨Z2105,(R Z6903 u75 75),Z2105,Z2105⟩,Z3417,Z4568⟩,⟨⟨(R u121 Z1270 121),(R Z5519 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2423,(R (R Z7578 u28 28) u92 92),Z2423,Z2423⟩,Z3642,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4980,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5549 u93 93),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7734 u28 28) u92 92),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R Z517 u12 12),Z5215,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1729,(R Z5670 u100 100),Z1729,Z1729⟩,(R u54 Z2725 54),Z4092⟩,⟨⟨(R u65 Z849 65),Z5320,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1975 u118 118),(R Z5833 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3059 121),(R Z4396 u93 93)⟩,⟨⟨(R Z1124 u118 118),(R (R Z5427 u93 93) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2207,(R (R Z6999 u28 28) u92 92),Z2207,Z2207⟩,Z3472,(R Z4636 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5000 u100 100),Z247,Z247⟩,⟨Z1553,(R Z5587 u100 100),Z1553,Z1553⟩,(R Z2556 u117 117),Z3754⟩,⟨⟨Z652,Z5237,Z652,Z652⟩,⟨Z1782,Z5715,Z1782,Z1782⟩,(R (R Z2850 u56 56) u63 63),Z4220⟩,⟨⟨(R u84 Z892 84),Z5341,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2013 71),(R (R (R Z6310 u28 28) u80 80) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4456 u117 117)⟩,⟨⟨(R u71 Z1158 71),Z5467,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,(R (R (R (R Z7192 u28 28) u75 75) u80 80) u92 92),Z2310,Z2310⟩,Z3548,Z4704⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5029,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1606,Z5611,Z1606,Z1606⟩,Z2620,Z3824⟩,⟨⟨(R (R Z704 u74 74) u80 80),Z5262,(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,⟨Z1879,(R Z5757 u117 117),Z1879,Z1879⟩,(R u57 Z2945 57),Z4263⟩,⟨⟨(R u84 Z997 84),Z5364,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2055 u56 56),(R (R Z6558 u28 28) u92 92),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3375,Z4535⟩,⟨⟨(R u84 Z1219 84),Z5492,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2386 126),(R (R (R Z7413 u28 28) u80 80) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3610,Z4939⟩⟩,⟨⟨⟨(R u1 Z405 1),Z5195,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1689 65),Z5641,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2668,Z3875⟩,⟨⟨Z773,Z5292,Z773,Z773⟩,⟨Z1931,Z5789,Z1931,Z1931⟩,(R u126 (R u121 Z2996 121) 126),Z4329⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5393 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3427,Z4583⟩,⟨⟨(R Z1282 u93 93),(R (R Z5526 u93 93) u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u127 Z2430 127),(R (R Z7591 u28 28) u92 92),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3649,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4962 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1336 u92 92),(R Z5534 u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u127 Z2439 127),Z7609,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3663⟩,⟨⟨Z447,Z5202,Z447,Z447⟩,⟨(R u65 Z1700 65),(R Z5655 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2693 120),Z4060⟩,⟨⟨Z782,Z5301,Z782,Z782⟩,⟨Z1951,(R Z5798 u117 117),Z1951,Z1951⟩,(R u57 Z3021 57),(R Z4353 u117 117)⟩,⟨⟨Z1082,Z5401,Z1082,Z1082⟩,⟨Z2131,(R Z6938 u80 80),Z2131,Z2131⟩,Z3445,Z4599⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4985,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5562 u93 93) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2491 108),(R (R Z7757 u28 28) u92 92),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3715⟩,⟨⟨Z620,(R Z5222 u93 93),Z620,Z620⟩,⟨Z1744,(R Z5685 u100 100),Z1744,Z1744⟩,(R Z2745 u61 61),Z4104⟩,⟨⟨Z859,(R (R Z5328 u93 93) u100 100),Z859,Z859⟩,⟨(R u7 Z1987 7),(R Z5853 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z1129,(R Z5448 u100 100),Z1129,Z1129⟩,⟨(R u108 Z2223 108),(R (R (R Z7058 u28 28) u74 74) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3493,Z4673⟩⟩,⟨⟨⟨Z293,Z5007,Z293,Z293⟩,⟨Z1559,(R (R Z5594 u100 100) u117 117),Z1559,Z1559⟩,(R u54 Z2573 54),Z3762⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5243 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5725,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u120 Z2910 120),Z4232⟩,⟨⟨(R u84 Z903 84),Z5346,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2022 71),Z6418,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318,(R Z4475 u100 100)⟩,⟨⟨(R u71 Z1171 71),Z5474,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2321 u61 61),(R (R (R Z7255 u28 28) u75 75) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3566,Z4924⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5036,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5620,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2637,Z3840⟩,⟨⟨(R u7 Z714 7),Z5271,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1899,(R Z5764 u117 117),Z1899,Z1899⟩,(R u121 Z2951 121),Z4279⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),Z5371,(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R (R Z2078 u72 72) u100 100),Z6634,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,Z3385,Z4548⟩,⟨⟨(R u57 Z1242 57),(R Z5504 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2394 126),(R (R (R Z7451 u28 28) u80 80) u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3618,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4969 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1341,(R (R Z5538 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u127 Z2444 127),(R (R Z7650 u28 28) u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3689⟩,⟨⟨Z459,(R Z5208 u93 93),Z459,Z459⟩,⟨Z1706,(R (R Z5659 u100 100) u117 117),Z1706,Z1706⟩,(R u84 Z2701 84),Z4071⟩,⟨⟨(R u1 Z817 1),(R Z5313 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1961,(R Z5812 u117 117),Z1961,Z1961⟩,(R u57 Z3034 57),(R Z4371 u93 93)⟩,⟨⟨(R u54 Z1095 54),(R Z5408 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6972 u28 28) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3452,Z4615⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4991 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1539 126),(R (R Z5568 u93 93) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z7816,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨Z632,(R Z5228 u93 93),Z632,Z632⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5696 u100 100),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R u62 (R u54 Z2789 54) 62),Z4195⟩,⟨⟨Z881,(R Z5332 u93 93),Z881,Z881⟩,⟨(R u7 Z1995 7),(R (R Z6062 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3206 126),Z4428⟩,⟨⟨(R u7 Z1139 7),Z5456,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z7076 u74 74) u80 80),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3503,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5014,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1585,Z5601,Z1585,Z1585⟩,Z2596,Z3784⟩,⟨⟨Z686,(R Z5250 u100 100),Z686,Z686⟩,⟨Z1819,(R Z5734 u117 117),Z1819,Z1819⟩,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R Z4239 u117 117)⟩,⟨⟨Z917,(R Z5352 u100 100),Z917,Z917⟩,⟨Z2035,(R (R Z6494 u28 28) u92 92),Z2035,Z2035⟩,Z3326,(R Z4488 u100 100)⟩,⟨⟨(R Z1203 u20 20),Z5481,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2345 u125 125),(R (R Z7310 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3579,Z4929⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5042,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5626,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2651,Z3860⟩,⟨⟨(R u7 Z725 7),Z5279,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1921 u117 117),(R Z5770 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2956 121),Z4289⟩,⟨⟨Z1032,(R Z5378 u117 117),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R (R (R Z6891 u28 28) u74 74) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3412,Z4561⟩,⟨⟨(R u57 Z1250 57),(R Z5514 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2405,Z7504,Z2405,Z2405⟩,Z3633,(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4974 u93 93),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1365 u28 28),(R Z5545 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2463,(R (R Z7695 u28 28) u92 92),Z2463,Z2463⟩,Z3694⟩,⟨⟨(R Z463 u12 12),Z5212,(R Z463 u12 12),(R Z463 u12 12)⟩,⟨Z1723,(R Z5666 u100 100),Z1723,Z1723⟩,(R u120 (R u84 Z2710 84) 120),Z4084⟩,⟨⟨(R u65 Z843 65),Z5317,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1971 u118 118),Z5821,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4383 u93 93)⟩,⟨⟨Z1110,(R Z5421 u93 93),Z1110,Z1110⟩,⟨Z2189,(R (R Z6994 u28 28) u92 92),Z2189,Z2189⟩,Z3469,Z4628⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4996 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 Z1545 126),(R Z5575 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2541 121),Z3739⟩,⟨⟨(R Z649 u93 93),(R Z5233 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1766,Z5711,Z1766,Z1766⟩,Z2837,Z4212⟩,⟨⟨(R Z887 u20 20),(R (R Z5336 u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2007 71),(R (R (R Z6130 u28 28) u74 74) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3255 127),Z4436⟩,⟨⟨(R u7 Z1146 7),Z5464,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R (R Z7135 u28 28) u74 74) u92 92),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3521,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5021,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u127 Z1597 127),Z5608,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2612 u118 118),Z3803⟩,⟨⟨(R (R Z701 u74 74) u80 80),Z5258,(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,⟨(R Z1839 u44 44),(R Z5743 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z2939 57),Z4253⟩,⟨⟨(R u84 Z948 84),(R Z5358 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2052,(R (R Z6542 u28 28) u92 92),Z2052,Z2052⟩,Z3341,Z4515⟩,⟨⟨(R u120 Z1212 120),Z5486,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2380 126),(R (R Z7343 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3595,Z4935⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5052 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1663 1),Z5636,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2663,Z3864⟩,⟨⟨Z762,Z5286,Z762,Z762⟩,⟨(R u54 Z1927 54),Z5777,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u121 Z2963 121),(R Z4300 u117 117)⟩,⟨⟨(R Z1072 u117 117),(R Z5386 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2112 121),(R Z6905 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3422,Z4571⟩,⟨⟨(R u121 Z1271 121),(R (R Z5521 u93 93) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2426 u63 63),(R (R Z7588 u28 28) u92 92),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3644,(R Z4954 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4981,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5552 u93 93),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7746 u28 28) u92 92),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3708⟩,⟨⟨Z599,Z5216,Z599,Z599⟩,⟨Z1732,(R Z5674 u100 100),Z1732,Z1732⟩,(R u54 Z2726 54),Z4097⟩,⟨⟨(R u65 Z851 65),Z5321,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1976 u118 118),Z5838,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3060 121),(R Z4399 u93 93)⟩,⟨⟨(R Z1125 u118 118),Z5433,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2210 u44 44),Z7009,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3475,Z4643⟩⟩,⟨⟨⟨Z267,Z5003,Z267,Z267⟩,⟨Z1554,(R Z5588 u100 100),Z1554,Z1554⟩,Z2560,Z3756⟩,⟨⟨Z653,Z5238,Z653,Z653⟩,⟨Z1787,Z5718,Z1787,Z1787⟩,(R u127 (R u120 Z2856 120) 127),Z4224⟩,⟨⟨(R u84 Z894 84),Z5342,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2016 71),(R Z6318 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4461⟩,⟨⟨(R u71 Z1163 71),Z5468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7203 u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3550,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5030,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1614,Z5612,Z1614,Z1614⟩,Z2623,Z3830⟩,⟨⟨Z705,Z5263,Z705,Z705⟩,⟨Z1882,Z5759,Z1882,Z1882⟩,(R u57 Z2946 57),Z4264⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z5366,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z2058,(R (R Z6562 u28 28) u92 92),Z2058,Z2058⟩,Z3376,(R Z4537 u117 117)⟩,⟨⟨(R u120 (R u84 Z1221 84) 120),Z5494,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u126 Z2388 126),(R (R (R Z7424 u28 28) u80 80) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5196 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R Z5643 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2669,Z3881⟩,⟨⟨Z774,Z5293,Z774,Z774⟩,⟨(R u54 Z1934 54),Z5790,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u126 (R u121 Z2997 121) 126),Z4331⟩,⟨⟨Z1076,Z5395,Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R (R Z6922 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3428,Z4591⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2431,(R (R Z7592 u28 28) u92 92),Z2431,Z2431⟩,Z3651,Z4958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4966 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5535 u93 93),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨Z2440,(R (R Z7633 u28 28) u92 92),Z2440,Z2440⟩,Z3666⟩,⟨⟨Z450,Z5203,Z450,Z450⟩,⟨(R u65 Z1701 65),(R Z5656 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2694,Z4063⟩,⟨⟨(R Z783 u12 12),(R Z5303 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1954,Z5802,Z1954,Z1954⟩,(R u57 Z3022 57),(R Z4355 u117 117)⟩,⟨⟨(R u54 Z1083 54),Z5403,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2136,(R Z6940 u80 80),Z2136,Z2136⟩,Z3446,Z4600⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4986,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5564 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z7768 u28 28) u92 92),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3716⟩,⟨⟨Z621,(R Z5224 u93 93),Z621,Z621⟩,⟨Z1746,(R Z5687 u100 100),Z1746,Z1746⟩,(R u62 (R u54 Z2777 54) 62),(R Z4108 u117 117)⟩,⟨⟨Z864,(R Z5329 u93 93),Z864,Z864⟩,⟨(R u7 Z1990 7),Z5855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4415 u93 93)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2241 u75 75),(R Z7062 u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3495,Z4675⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z5008 u117 117),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R Z1578 u63 63),Z5598,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2576,Z3763⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5247 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5728 u117 117),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u120 Z2911 120),Z4235⟩,⟨⟨(R u84 Z905 84),Z5347,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2023 71),Z6422,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319,(R Z4476 u100 100)⟩,⟨⟨(R u71 Z1172 71),Z5475,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R Z7295 u80 80),Z2336,Z2336⟩,Z3569,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5037,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1634,(R Z5621 u117 117),Z1634,Z1634⟩,Z2642,Z3854⟩,⟨⟨(R u7 Z716 7),Z5272,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,Z5766,Z1902,Z1902⟩,(R u121 Z2952 121),Z4283⟩,⟨⟨(R u84 (R u68 Z1015 68) 84),Z5374,(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨Z2083,Z6646,Z2083,Z2083⟩,Z3386,Z4555⟩,⟨⟨(R u57 Z1244 57),(R Z5511 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2401,(R Z7466 u80 80),Z2401,Z2401⟩,Z3619,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4971 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1355,(R Z5540 u93 93),Z1355,Z1355⟩,⟨(R u127 Z2446 127),Z7676,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3690⟩,⟨⟨Z460,Z5209,Z460,Z460⟩,⟨Z1712,(R Z5661 u100 100),Z1712,Z1712⟩,(R u120 Z2703 120),(R Z4076 u100 100)⟩,⟨⟨(R u1 Z821 1),Z5314,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1963,Z5817,Z1963,Z1963⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨Z1105,Z5410,Z1105,Z1105⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6976,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3454,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4992 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1541 126),(R Z5570 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2524 57),Z3735⟩,⟨⟨Z638,(R Z5229 u93 93),Z638,Z638⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5698 u100 100) u117 117),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R u62 (R u54 Z2790 54) 62),Z4196⟩,⟨⟨Z882,(R Z5333 u93 93),Z882,Z882⟩,⟨(R u7 Z1996 7),Z6070,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3209 126),Z4429⟩,⟨⟨(R u7 Z1141 7),Z5458,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R (R Z7097 u28 28) u74 74) u92 92),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3505,Z4685⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5015,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u127 Z1586 127),Z5602,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2607 u118 118),Z3787⟩,⟨⟨Z687,(R Z5252 u100 100),Z687,Z687⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z4240 u117 117)⟩,⟨⟨(R Z938 u20 20),(R Z5355 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2041,Z6530,Z2041,Z2041⟩,Z3333,(R Z4492 u100 100)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),Z5482,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2346 u125 125),(R (R Z7322 u28 28) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3589,Z4931⟩⟩,⟨⟨⟨Z387,(R Z5043 u117 117),Z387,Z387⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z5628 u117 117),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,Z2660,Z3861⟩,⟨⟨(R u71 Z745 71),(R Z5281 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1923 u117 117),Z5772,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2957 121),Z4291⟩,⟨⟨Z1038,Z5380,Z1038,Z1038⟩,⟨(R u57 Z2097 57),(R Z6895 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3413,Z4563⟩,⟨⟨(R u57 Z1251 57),(R Z5515 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2406,(R (R Z7529 u28 28) u92 92),Z2406,Z2406⟩,Z3635,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4975 u93 93) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5546 u93 93),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7705,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3696⟩,⟨⟨(R Z514 u12 12),Z5213,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1724,(R Z5667 u100 100),Z1724,Z1724⟩,(R u54 Z2722 54),Z4087⟩,⟨⟨(R u65 Z845 65),Z5318,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1973 u118 118),(R Z5824 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4387 u93 93)⟩,⟨⟨Z1114,(R Z5424 u93 93),Z1114,Z1114⟩,⟨Z2200,(R (R Z6995 u28 28) u92 92),Z2200,Z2200⟩,Z3470,Z4631⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4997 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1546 126),(R (R Z5577 u93 93) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2542 121),Z3741⟩,⟨⟨(R Z650 u93 93),(R Z5235 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1768,Z5712,Z1768,Z1768⟩,(R (R Z2846 u56 56) u63 63),Z4215⟩,⟨⟨(R Z890 u20 20),(R Z5338 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u71 Z2010 71),(R Z6138 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z3256 127),Z4448⟩,⟨⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R (R Z7178 u28 28) u75 75) u92 92),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3545,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5023,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u127 Z1598 127),Z5609,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2613,Z3806⟩,⟨⟨(R Z702 u80 80),Z5259,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1842 u4 4) u44 44),Z5745,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R u57 Z2940 57),Z4255⟩,⟨⟨(R u84 Z952 84),(R (R Z5359 u100 100) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2053 u56 56),(R (R Z6546 u28 28) u92 92),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3372,Z4519⟩,⟨⟨(R u120 (R u84 Z1215 84) 120),Z5488,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u126 Z2382 126),(R (R Z7360 u28 28) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3596,Z4937⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5193,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),Z5638,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2664,Z3866⟩,⟨⟨Z768,(R Z5288 u117 117),Z768,Z768⟩,⟨Z1928,(R Z5779 u117 117),Z1928,Z1928⟩,(R (R u121 Z2964 121) u125 125),Z4307⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5390,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R Z6906 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3424,Z4572⟩,⟨⟨(R u121 Z1276 121),(R (R Z5522 u93 93) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2427 u63 63),(R (R Z7589 u28 28) u92 92),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3645,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4982,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5553 u93 93),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7752 u28 28) u92 92),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3710⟩,⟨⟨Z609,Z5217,Z609,Z609⟩,⟨Z1734,(R (R Z5676 u100 100) u117 117),Z1734,Z1734⟩,(R u54 Z2729 54),Z4099⟩,⟨⟨(R u65 Z853 65),Z5322,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),(R Z5839 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3071,(R Z4400 u93 93)⟩,⟨⟨(R Z1126 u118 118),Z5437,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2212 u44 44),Z7015,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3488,Z4655⟩⟩,⟨⟨⟨Z268,Z5004,Z268,Z268⟩,⟨Z1555,(R Z5590 u100 100),Z1555,Z1555⟩,Z2563,Z3757⟩,⟨⟨Z654,Z5239,Z654,Z654⟩,⟨Z1788,Z5719,Z1788,Z1788⟩,(R u120 Z2858 120),Z4228⟩,⟨⟨Z897,Z5343,Z897,Z897⟩,⟨(R u71 Z2018 71),(R (R Z6362 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4463⟩,⟨⟨(R u71 Z1165 71),(R Z5469 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7204 u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3551,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5031,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5613 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2632,Z3833⟩,⟨⟨(R u7 Z707 7),(R Z5264 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1885,Z5761,Z1885,Z1885⟩,(R u57 Z2947 57),(R Z4267 u100 100)⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),Z5367,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u120 Z2059 120),(R (R Z6566 u28 28) u92 92),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3380,(R Z4539 u117 117)⟩,⟨⟨(R u120 Z1223 120),(R Z5495 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2390 126),(R Z7436 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3614,Z4941⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5197,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R Z5648 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2674,Z4055⟩,⟨⟨Z778,(R Z5294 u117 117),Z778,Z778⟩,⟨(R u54 Z1936 54),Z5791,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u126 (R u121 Z2998 121) 126),Z4345⟩,⟨⟨Z1077,Z5397,Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z6926,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3430,Z4592⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5530 u93 93) u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2433 127),(R (R Z7594 u28 28) u92 92),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3656,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4967 u93 93) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1338 u74 74) u92 92),(R Z5536 u93 93),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R u127 Z2441 127),(R (R Z7645 u28 28) u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3670⟩,⟨⟨Z457,(R Z5204 u117 117),Z457,Z457⟩,⟨(R u65 Z1703 65),(R Z5657 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u84 Z2696 84),(R Z4067 u93 93)⟩,⟨⟨Z811,Z5305,Z811,Z811⟩,⟨Z1957,(R Z5803 u117 117),Z1957,Z1957⟩,(R u57 Z3032 57),(R Z4356 u117 117)⟩,⟨⟨Z1088,(R Z5404 u117 117),Z1088,Z1088⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6961 u28 28) u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3449,Z4603⟩⟩,⟨⟨⟨Z194,(R Z4987 u117 117),Z194,Z194⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5566 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,Z7774,Z2507,Z2507⟩,Z3719⟩,⟨⟨Z626,(R Z5225 u93 93),Z626,Z626⟩,⟨Z1755,(R (R Z5689 u100 100) u117 117),Z1755,Z1755⟩,(R u62 (R u54 Z2780 54) 62),Z4115⟩,⟨⟨Z869,(R Z5330 u93 93),Z869,Z869⟩,⟨(R u7 Z1992 7),(R Z5858 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3119 u92 92) u128 128),(R Z4416 u93 93)⟩,⟨⟨(R u7 Z1135 7),Z5454,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2271 108),(R (R Z7070 u74 74) u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3498,Z4676⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z5010,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R Z1579 u63 63),Z5599,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u54 Z2579 54),Z3764⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5248 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1816 u67 67) u100 100),Z5732,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u120 Z2914 120),Z4236⟩,⟨⟨Z908,(R Z5348 u117 117),Z908,Z908⟩,⟨Z2030,Z6446,Z2030,Z2030⟩,Z3321,(R Z4483 u100 100)⟩,⟨⟨(R u71 Z1175 71),Z5476,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2342 u125 125),(R (R (R Z7297 u28 28) u80 80) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3570,Z4926⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5038 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5623,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,Z2645,Z3858⟩,⟨⟨(R u7 Z719 7),(R Z5273 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1919,Z5768,Z1919,Z1919⟩,(R u121 Z2953 121),Z4284⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z5375,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u57 Z2086 57),Z6650,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388,Z4559⟩,⟨⟨(R u57 Z1245 57),(R Z5512 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2402,(R (R Z7491 u28 28) u92 92),Z2402,Z2402⟩,Z3620,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4972 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),(R Z5543 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2449,(R (R Z7690 u28 28) u92 92),Z2449,Z2449⟩,Z3691⟩,⟨⟨(R Z461 u12 12),(R Z5210 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1714,(R Z5664 u100 100),Z1714,Z1714⟩,(R u120 (R u84 Z2705 84) 120),Z4081⟩,⟨⟨(R u1 Z823 1),(R Z5315 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1965,Z5818,Z1965,Z1965⟩,(R u121 Z3046 121),(R Z4377 u93 93)⟩,⟨⟨Z1107,(R Z5413 u117 117),Z1107,Z1107⟩,⟨(R u108 Z2164 108),Z6980,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3456,Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4994 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1542 126),(R Z5572 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2525 57),Z3737⟩,⟨⟨(R Z646 u93 93),(R Z5230 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1764 u66 66) u100 100),(R (R Z5703 u100 100) u117 117),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4200 u93 93)⟩,⟨⟨Z884,(R Z5334 u93 93),Z884,Z884⟩,⟨(R u7 Z1997 7),Z6082,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z4431⟩,⟨⟨(R u7 Z1143 7),Z5459,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R (R Z7108 u28 28) u74 74) u92 92),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3517,Z4687⟩⟩,⟨⟨⟨(R u7 Z312 7),Z5016,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u127 Z1588 127),Z5603,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2608 u118 118),Z3789⟩,⟨⟨(R (R Z699 u74 74) u80 80),(R (R Z5254 u100 100) u117 117),(R (R Z699 u74 74) u80 80),(R (R Z699 u74 74) u80 80)⟩,⟨Z1824,(R Z5739 u117 117),Z1824,Z1824⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4247⟩,⟨⟨(R Z940 u20 20),(R Z5356 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2048,(R (R Z6534 u28 28) u92 92),Z2048,Z2048⟩,Z3337,(R Z4496 u100 100)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z5483,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2347 u125 125),(R (R Z7333 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3591,Z4932⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5045,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5630,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,Z2661,Z3862⟩,⟨⟨(R u71 Z746 71),Z5283,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,(R u121 Z2961 121),Z4292⟩,⟨⟨Z1041,Z5383,Z1041,Z1041⟩,⟨(R u57 Z2100 57),(R Z6901 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3415,Z4567⟩,⟨⟨(R u121 Z1265 121),(R (R Z5517 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2408,(R (R Z7568 u28 28) u92 92),Z2408,Z2408⟩,Z3641,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4979 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1389 u92 92),(R (R Z5547 u93 93) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7710,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3703⟩,⟨⟨(R Z515 u12 12),Z5214,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1726,(R (R Z5668 u100 100) u117 117),Z1726,Z1726⟩,(R u54 Z2723 54),Z4091⟩,⟨⟨(R u65 Z847 65),Z5319,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1974 u118 118),Z5826,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4391 u93 93)⟩,⟨⟨Z1119,(R Z5425 u93 93),Z1119,Z1119⟩,⟨Z2204,(R (R Z6998 u28 28) u92 92),Z2204,Z2204⟩,Z3471,Z4632⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4998 u100 100) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1547 u93 93),(R (R Z5582 u93 93) u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u121 Z2547 121),Z3752⟩,⟨⟨(R Z651 u93 93),Z5236,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1773,(R Z5713 u117 117),Z1773,Z1773⟩,(R (R Z2849 u56 56) u63 63),Z4216⟩,⟨⟨(R u84 Z891 84),(R Z5340 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2012 71),(R (R (R Z6194 u28 28) u75 75) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3257 127),Z4451⟩,⟨⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,(R Z7182 u75 75),Z2295,Z2295⟩,Z3546,Z4703⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5025 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1600 u93 93),Z5610,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2619,Z3823⟩,⟨⟨(R Z703 u74 74),Z5261,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1871,(R Z5748 u117 117),Z1871,Z1871⟩,(R u57 Z2941 57),(R Z4259 u93 93)⟩,⟨⟨(R Z969 u67 67),Z5363,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2054 u56 56),(R (R Z6550 u28 28) u92 92),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3373,Z4523⟩,⟨⟨(R u120 Z1217 120),(R Z5490 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 Z2384 126),(R (R (R Z7401 u28 28) u80 80) u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3609,(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z5194 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1672 1),(R Z5639 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2666,Z3868⟩,⟨⟨Z772,Z5290,Z772,Z772⟩,⟨(R u54 Z1930 54),(R Z5784 u117 117),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4315 u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5391,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R (R (R Z6907 u28 28) u75 75) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425,(R Z4576 u117 117)⟩,⟨⟨(R u121 Z1277 121),(R (R Z5525 u93 93) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2429,(R (R Z7590 u28 28) u92 92),Z2429,Z2429⟩,Z3647,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4983,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1393 u75 75),(R (R Z5555 u93 93) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u108 Z2481 108),(R (R Z7753 u28 28) u92 92),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3712⟩,⟨⟨Z615,(R Z5218 u117 117),Z615,Z615⟩,⟨Z1735,(R Z5681 u100 100),Z1735,Z1735⟩,Z2735,Z4100⟩,⟨⟨(R u65 Z854 65),(R Z5323 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z5841,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4403 u93 93)⟩,⟨⟨(R Z1127 u118 118),(R Z5439 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2213 u44 44),Z7025,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3489,Z4656⟩⟩,⟨⟨⟨Z269,Z5005,Z269,Z269⟩,⟨Z1556,(R Z5591 u100 100),Z1556,Z1556⟩,(R u54 Z2566 54),Z3759⟩,⟨⟨Z657,Z5241,Z657,Z657⟩,⟨Z1791,(R Z5721 u117 117),Z1791,Z1791⟩,(R u127 (R u120 Z2859 120) 127),Z4229⟩,⟨⟨Z899,Z5344,Z899,Z899⟩,⟨(R u71 Z2019 71),Z6370,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4464⟩,⟨⟨(R u71 Z1167 71),Z5471,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z7217 u28 28) u75 75) u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3563,Z4921⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R Z5032 u117 117),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2634,Z3835⟩,⟨⟨(R u7 Z710 7),Z5266,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1893,Z5762,Z1893,Z1893⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4271⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),Z5368,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u120 Z2064 120),Z6602,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3382,(R Z4540 u117 117)⟩,⟨⟨(R u120 (R u84 Z1226 84) 120),Z5497,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u126 Z2391 126),(R (R (R Z7444 u28 28) u80 80) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3615,Z4942⟩⟩,⟨⟨⟨(R (R Z436 u74 74) u75 75),Z5198,(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨(R u65 Z1695 65),(R Z5653 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2680,Z4056⟩,⟨⟨(R Z779 u12 12),Z5298,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1937,Z5794,Z1937,Z1937⟩,Z3018,Z4347⟩,⟨⟨Z1079,Z5398,Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z6934 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441,Z4595⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5532 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u127 Z2435 127),(R (R Z7595 u28 28) u92 92),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3658,Z4960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22503 ok22503)
