import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s32133 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 1053934678895558696) (lf 1335331) (lf 1335331)) (node (lf 4228259873) (lf 8265096220299510841420) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076771388835266596) (lf 7305604288900155785236) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1138699) (lf 1144006673658003496) (lf 1138699) (lf 1138699)) (node (lf 2751766537) (lf 112161729380396) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 882780302010253320) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856946257) (lf 8191237156723686408214) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11879456905) (lf 6346436651858344083484) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 123157382692916) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 7231799291609604079624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140204243271870) (lf 8191102056431446442020) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120407194837147) (lf 8855392004271011168284) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 12482838586) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 8781587002582412951560) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 8781623053369664536624) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 119858042454056) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 9371999943915899535436) (lf 1613893) (lf 1613893)) (node (lf 58830516477995) (lf 7674611227969055965204) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112709673787525) (lf 12214951990) (lf 112709673787525) (lf 112709673787525)) (node (lf 58827831877675) (lf 8634103141776224976940) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124497688531386436) (lf 882793496149786656) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007735) (lf 7010510430214329516058) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 3288702993) (lf 8264979114614571089974) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 7674566185375712411656) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 6494019617145101828134) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635340) (lf 131951865233436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1531963) (lf 8855419042361449857082) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 8191020978444014092300) (lf 8523604047) (lf 8523604047)) (node (lf 3522881) (lf 7674737355146901635140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 810742495758942252) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878448541828) (lf 9372026969911710318676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742797) (lf 6493947550754970746902) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723245044590002182) (lf 1105992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 7527109350565335220276) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 882809988421550142) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 8191327230915257237530) (lf 1728691) (lf 1728691))) (node (node (lf 14295670933) (lf 6863008536317934354460) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 7969741112153366380552) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 8781505954281794551846) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 9371720700947792756776) (lf 2080595991) (lf 2080595991)) (node (lf 1532085) (lf 13690830920) (lf 1532085) (lf 1532085)) (node (lf 1843297) (lf 7010483400919983849484) (lf 1843297) (lf 1843297)) (node (lf 3375437) (lf 8781623065464292442182) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 85766739034123) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 9371765739143089799212) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 131956428636256) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584177088541343790) (lf 7305658333195195957270) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1187857) (lf 1026943869671735392) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 112162266251316) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 5460866824533992112136) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 7231979448788838760480) (lf 1007707) (lf 1007707))) (node (node (lf 10805747849) (lf 981870486714122268) (lf 10805747849) (lf 10805747849)) (node (lf 12148170917) (lf 8855446061760190873654) (lf 12148170917) (lf 12148170917)) (node (lf 6510288981) (lf 7969849198544423469064) (lf 6510288981) (lf 6510288981)) (node (lf 3162407) (lf 7969885246033140170794) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (node (lf 96114251522628260181950494) (lf 1144034160575987784) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709957996704) (lf 7969876222341210996748) (lf 123709957996704) (lf 123709957996704)) (lf 3408215)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 8265060171711282511912) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 8855392030659290234956) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 6272613642368306118676) (lf 15369543845) (lf 15369543845))) (node (node (lf 614411) (lf 1053936880133685292) (lf 614411) (lf 614411)) (node (lf 11342766245) (lf 8412670155297269645356) (lf 11342766245) (lf 11342766245)) (node (lf 129207314800843) (lf 855760903269236748) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171728) (lf 7674755344256643710998) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14027202705) (lf 756690504137375772) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 125356405981236) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353741) (lf 8191029983444245594120) (lf 132506252353741) (lf 132506252353741)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 8634058096983858167836) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 8043699252721969889338) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244826) (lf 5682263784414951669772) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178809) (lf 8781532989073698357310) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 8634085125178692206632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 8412724220483030745172) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288167125515646877738) (lf 8781442893991406600212) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 6346382602072256233604) (lf 1026922978950807610) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 131952938975276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124497688531337228) (lf 891802894427799588) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007715) (lf 7305703371390492999706) (lf 1007715) (lf 1007715))) (node (node (lf 7748434236364146507923) (lf 8633850931400998748188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 8855274924974350483510) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 7231862342004387381256) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 7231916401692590342182) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 9372026939125384740892) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 8855446063959214129210) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862875) (lf 7674521151578461880332) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227975) (lf 7969930296323065118788) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 8412526040109193527340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 125358956118106) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 8191048005539336503318) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433745) (lf 131948912115723) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 8855274923874838855732) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1071961172771455038) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 7674584212968361459744) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 8264961085922410414108) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 8043735279319965663286) (lf 12550840499) (lf 12550840499)) (node (lf 117112082825364) (lf 7674611221371986198536) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293467) (lf 7674737338654227218470) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 7527082322370501181480) (lf 6375596055) (lf 6375596055)) (node (lf 1482909) (lf 981901273039798344) (lf 1482909) (lf 1482909)) (node (lf 53332287299617) (lf 7969732107153134878732) (lf 53332287299617) (lf 53332287299617)) (lf 3490125))) (node (node (node (lf 1630343) (lf 1053928084040663068) (lf 1630343) (lf 1630343)) (node (lf 819747502366670982) (lf 9371783753541599313964) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 48933166948361) (lf 128658162139236) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090799) (lf 7010528442413815775254) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957261) (lf 15301927012) (lf 5435957261) (lf 5435957261)) (node (lf 11879686285) (lf 8265096207105371308084) (lf 11879686285) (lf 11879686285)) (node (lf 1712209) (lf 6272523563778688778248) (lf 1712209) (lf 1712209)) (node (lf 208915397509228) (lf 8191210140623480274976) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 87970997764232) (lf 1053928081825792028) (lf 87970997764232) (lf 87970997764232)) (node (lf 99517749035156) (lf 8855464076158700388406) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101272277) (lf 7674728314962298044424) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 7674701315354766327856) (lf 3309863) (lf 3309863))) (node (node (lf 2214830097) (lf 837761894499958824) (lf 2214830097) (lf 2214830097)) (node (lf 140200551866543) (lf 1080987063388209224) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 7969930265536739541004) (lf 7181475939) (lf 7181475939)) (lf 3391835)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 8043735271623384268840) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9371954907919625748556) (lf 14161584323) (lf 14161584323)) (node (lf 1876137) (lf 7305631310497920057364) (lf 1876137) (lf 1876137))) (node (node (lf 1663115) (lf 1026919680415924276) (lf 1663115) (lf 1663115)) (node (lf 97318121808009) (lf 9371900847131911159852) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478226456714) (lf 855766400827375638) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1657386792527724592) (lf 6051252716781923729434) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1812111379) (lf 8264898035527627112476) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670284) (lf 7674539163777948139528) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3318163) (lf 8191210142822503530532) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 8634085118581622439964) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1107989974220161174) (lf 8265096210403906191418) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 8781541996272953114686) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 8634103139577201721384) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 8634103163766457532500) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411765419) (lf 7674728321559367811092) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980775231620) (lf 112159246352456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102816082649251) (lf 9372026947921477763116) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 792727000757698602) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 8191210137324945391642) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 7822230220953321111580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080961229026328744) (lf 1008906378532159542) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1744981) (lf 8191093033839028895752) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 7969786164642314584102) (lf 3260687) (lf 3260687))) (node (node (lf 10805813397) (lf 774711499716657192) (lf 10805813397) (lf 10805813397)) (node (lf 12819325099) (lf 8855464078357723643962) (lf 12819325099) (lf 12819325099)) (node (lf 140202699612367) (lf 7010456379322219577356) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424585) (lf 7674755370644922777670) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 9371756731943835041836) (lf 1368103) (lf 1368103)) (node (lf 113263053914246) (lf 139652607492186) (lf 113263053914246) (lf 113263053914246)) (node (lf 1957999) (lf 7305631311597431685142) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 1026937272333533268) (lf 1695883) (lf 1695883)) (node (lf 11068532859376786292772) (lf 1008905279020531764) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 936857581996605510) (lf 7449862223) (lf 7449862223)) (node (lf 974903) (lf 7305658338692754096160) (lf 974903) (lf 974903))) (node (node (lf 12282224791) (lf 8855256896282189807644) (lf 12282224791) (lf 12282224791)) (node (lf 12282388643) (lf 8634031089679745056822) (lf 12282388643) (lf 12282388643)) (node (lf 5973270551) (lf 7453277314084833198088) (lf 5973270551) (lf 5973270551)) (node (lf 3473693) (lf 8191291208715307974694) (lf 3473693) (lf 3473693))) (node (node (lf 12819112095) (lf 98967321215016) (lf 12819112095) (lf 12819112095)) (node (lf 4228341815) (lf 1053958868151468104) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738332016672) (lf 7969759128750899150860) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 92368037019688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 1008900880974020652) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 9371999957110039068772) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 7674638250666331865110) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288604689) (lf 15704342539) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 8855392017465150701620) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 7969624018563054534664) (lf 62127843418185) (lf 62127843418185)) (node (lf 14093884496544902529086) (lf 7674737335355692335136) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118757994430600) (lf 8412634117704157593628) (lf 118757994430600) (lf 118757994430600)) (node (lf 4228309031) (lf 139650191573046) (lf 4228309031) (lf 4228309031)) (node (lf 1794139) (lf 7453376393276635529224) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 7305793455477668479024) (lf 3244331) (lf 3244331))) (node (node (lf 10805829789) (lf 8633913988392851816488) (lf 10805829789) (lf 10805829789)) (node (lf 860289795624386718) (lf 1080989262411497544) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 6051207677487115059220) (lf 15772442819) (lf 15772442819)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 8634031081983163662376) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 9371972922318135263308) (lf 15235342531) (lf 15235342531)) (node (lf 59930565173291) (lf 7969732111551181389844) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 80999653353768227677749252) (lf 837769595577647158) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792726454291169416) (lf 123156845821996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921925) (lf 936833392740794394) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174948529) (lf 7010483408616565243930) (lf 16174948529) (lf 16174948529))) (node (node (lf 10403094675) (lf 8855193845887406506012) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 9371999930721760002100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670224) (lf 6493974564656153624584) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3227913) (lf 7969885242734605287460) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 8634103132980131954716) (lf 18143888236557) (lf 18143888236557)) (node (lf 450613) (lf 8855392020763685584954) (lf 450613) (lf 450613)) (node (lf 8523620447) (lf 7305577262904345001996) (lf 8523620447) (lf 8523620447)) (node (lf 3277119) (lf 8781587032269226901566) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 131952670539816) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311429) (lf 131955623329876) (lf 125907840311429) (lf 125907840311429)) (node (lf 129207784521898) (lf 7674755343157132083220) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647185) (lf 123151745351691) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 100067638165556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 891809491497566256) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 8191246166121964421146) (lf 2023635) (lf 2023635))) (node (node (lf 12147990677) (lf 98966515908636) (lf 12147990677) (lf 12147990677)) (node (lf 1080961228892078224) (lf 1144014369366540342) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486623764) (lf 7231871349203642138632) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227925) (lf 7305766428382346068006) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 8412490009113151242280) (lf 2214846491) (lf 2214846491)) (node (lf 12550758555) (lf 8855491099955487916090) (lf 12550758555) (lf 12550758555)) (node (lf 1144037465621479582) (lf 6051252709085342334988) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244363) (lf 7969930297422576746566) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 9060286475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928735012546469894) (lf 8412535047308448284716) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 44535120453701) (lf 8634103170363527299168) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574767) (lf 6493992586751244533782) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433759) (lf 1026940570868416602) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 1080962874132201524) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 972891876573773904) (lf 16040730831) (lf 16040730831)) (node (lf 2023641) (lf 7305703374689027883040) (lf 2023641) (lf 2023641))) (node (node (lf 14563860629) (lf 8855274910680699322396) (lf 14563860629) (lf 14563860629)) (node (lf 1482805) (lf 8634058111277509328950) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315781190) (lf 8781442887394336833544) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3178789) (lf 7969849217236121141290) (lf 3178789) (lf 3178789))) (node (node (lf 14966579355) (lf 819747495990444072) (lf 14966579355) (lf 14966579355)) (node (lf 8523341879) (lf 1026940568519524424) (lf 8523341879) (lf 8523341879)) (node (lf 123710025113761) (lf 7674701295563557027852) (lf 123710025113761) (lf 123710025113761)) (lf 3473749))) (node (node (node (lf 92918464454789) (lf 11275395112) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786663433) (lf 1080958476085690412) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 9372026982006338224234) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9372026984762365821102) (lf 8191210135125922136086) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805715085) (lf 17046757502) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (node (lf 62127843385361) (lf 6051207670890045292552) (lf 62127843385361) (lf 62127843385361)) (node (lf 140204310388927) (lf 7010510435711887654948) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738707987) (lf 8043735265026314502172) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 918836583665827898) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844703002650) (lf 8781541966586139164680) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3457325) (lf 7969885249331675054128) (lf 3457325) (lf 3457325))) (node (node (lf 15100813469) (lf 981877083783888936) (lf 15100813469) (lf 15100813469)) (node (lf 1144019320927797406) (lf 17046683720) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 59930162520133) (lf 6125012668180596998164) (lf 59930162520133) (lf 59930162520133)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1080956277062434856) (lf 2617548835) (lf 2617548835)) (node (lf 401441) (lf 8412670172889455689804) (lf 401441) (lf 401441)) (node (lf 13134604257418382180388) (lf 7674539170375017906196) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 106507) (lf 94567328710700) (lf 106507) (lf 106507)) (node (lf 3288670217) (lf 8633995055385167888428) (lf 3288670217) (lf 3288670217)) (node (lf 120410282221763) (lf 666609718516678668) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856946225) (lf 7674737329858134196246) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14026940553) (lf 6641584557038233780252) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 8634085131775761973300) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 7305586267904576503816) (lf 123709085573325) (lf 123709085573325)) (node (lf 140204243140798) (lf 7969759141945038684196) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407060603027) (lf 9371900838335818137628) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 1080966172667084858) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 8191327221019652587528) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 7305793463174249873470) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 9371927866530652176424) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042021443) (lf 9372026965513663807564) (lf 55531042021443) (lf 55531042021443)) (node (lf 109412288176133265261609034) (lf 8781415872393642328084) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552868493) (lf 1144014369970962486) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 8855464070661142249516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12248998395249496195084) (lf 936836691275677728) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 7674593216869081333786) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 7822194192156302082076) (lf 14161207443) (lf 14161207443)) (node (lf 7583703085) (lf 8412553067204515938358) (lf 7583703085) (lf 7583703085)) (node (lf 745555) (lf 6125057697579801018376) (lf 745555) (lf 745555)) (node (lf 3195149) (lf 7010528451209908797478) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 139648446742556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576050203) (lf 9371927876426256826426) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523603999) (lf 8781316788803793485836) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 7969885260326791331908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 7527082324569524437036) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 8412724223781565628506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742765) (lf 7010456384819777716246) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187979) (lf 589835) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 8264979113515059462196) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 936853183950094398) (lf 6376005711) (lf 6376005711)) (node (lf 135255098540210) (lf 8781623041275036631066) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117110136348821) (lf 819740898920677404) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840803) (lf 8633995060882726027318) (lf 3959840803) (lf 3959840803)) (node (lf 119311307415701) (lf 8191102041038283653128) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195163) (lf 7305793449980110340134) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 6715425583125804515368) (lf 4228112411) (lf 4228112411)) (node (lf 1532077) (lf 1053954470104891464) (lf 1532077) (lf 1532077)) (node (lf 53332690018385) (lf 7231844329804901122060) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391821) (lf 8781650087062056714310) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122439) (lf 85771235688476) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 837764093523214380) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964745) (lf 139653010145376) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538449985582) (lf 7674593214670058078230) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (node (lf 11611234445) (lf 8633995059783214399540) (lf 11611234445) (lf 11611234445)) (node (lf 16040714439) (lf 5682227753418909384712) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 7305766425083811184672) (lf 1007675) (lf 1007675))) (node (node (lf 14563942549) (lf 1008892084880998428) (lf 14563942549) (lf 14563942549)) (node (lf 12148170901) (lf 9371954895824997842998) (lf 12148170901) (lf 12148170901)) (node (lf 5973385289) (lf 8191210127429340741640) (lf 5973385289) (lf 5973385289)) (node (lf 3211559) (lf 8781541985277836836906) (lf 3211559) (lf 3211559))) (node (node (lf 2214846493) (lf 8633895973994342301736) (lf 2214846493) (lf 2214846493)) (node (lf 105015911309487) (lf 1026943867054456904) (lf 105015911309487) (lf 105015911309487)) (node (lf 1013431976446263456) (lf 8781532961585907662860) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 8412634124301227360296) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 8265123241897275113548) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 6493974571253223391252) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1155211) (lf 1080958477897957420) (lf 1155211) (lf 1155211)) (node (lf 97318121824393) (lf 116559775957036) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314768067) (lf 882782501033508876) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792662171696) (lf 7969903249436533407766) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7674638256168252833928) (lf 7527028272577902870556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 8634103146174271488052) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 5903651732698609958920) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 8191147092427720228900) (lf 3195139) (lf 3195139))) (node (node (lf 6862900449933387776138) (lf 8855419025868775440412) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135801968320663) (lf 8412634134196832010298) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489179290) (lf 5903624713299868942348) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277113) (lf 7674737351848366751806) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 8855446054063609479208) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042086981) (lf 123159530176596) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176132714901618730) (lf 7969849205141493235732) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 7526974222789667537028) (lf 12482723851) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204361732267) (lf 139649520484396) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082885) (lf 936838890701586468) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007699) (lf 8191147086930162090010) (lf 1007699) (lf 1007699))) (node (node (lf 1220629) (lf 8855211860285916020764) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 918834384642572342) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 7305649318299359805448) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7305703377987562766374) (lf 3162383) (lf 3162383))) (node (node (lf 10805813403) (lf 6641602578033813061672) (lf 10805813403) (lf 10805813403)) (node (lf 11585104751532957843482) (lf 9371954898024021098554) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025195679) (lf 6051225687487578062860) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 8191291225207982391364) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 98967589650476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528771) (lf 8634103167064992415834) (lf 4899528771) (lf 4899528771)) (node (lf 7315693645) (lf 6493974572352735019030) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 954875280248963148) (lf 1695889) (lf 1695889)) (node (lf 59926403964965) (lf 918833285130944564) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731147) (lf 891820486613844036) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 6494001599448057430048) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 8412535038512355262492) (lf 3691241495) (lf 3691241495)) (node (lf 12148170915) (lf 8265096208204882935862) (lf 12148170915) (lf 12148170915)) (node (lf 118761551593620) (lf 7010555456314998652936) (lf 118761551593620) (lf 118761551593620)) (node (lf 3375389) (lf 7969885243834116915238) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 7822230227550390878248) (lf 6375858207) (lf 6375858207)) (node (lf 1417373) (lf 1008922871206674504) (lf 1417373) (lf 1417373)) (node (lf 1585320401457315920) (lf 7010510422517748121612) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539277))) (node (node (node (lf 1122313) (lf 774711504212951080) (lf 1122313) (lf 1122313)) (node (lf 819750800968704134) (lf 918828887084433452) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933703852041) (lf 131956697071716) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735759) (lf 7010555464011580047382) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214731785) (lf 15301640203) (lf 2214731785) (lf 2214731785)) (node (lf 11611185293) (lf 8412670159695316156468) (lf 11611185293) (lf 11611185293)) (node (lf 62127843434569) (lf 6493884492663606050824) (lf 62127843434569) (lf 62127843434569)) (node (lf 2089087) (lf 8781505950983259668512) (lf 2089087) (lf 2089087))) (node (node (lf 118757994446996) (lf 1080949679992668188) (lf 118757994446996) (lf 118757994446996)) (node (lf 1499191) (lf 9371972910223507357750) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 7969876220142187741192) (lf 15101272277) (lf 15101272277)) (node (lf 3326247) (lf 7969849220534656024624) (lf 3326247) (lf 3326247))) (node (node (lf 53328528777233) (lf 7822257249148155150376) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551866527) (lf 1144037459110920264) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772459235) (lf 8191291194421656813580) (lf 15772459235) (lf 15772459235)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 8265096200508301541416) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 125358016593996) (lf 15235326147) (lf 15235326147)) (node (lf 1974441) (lf 7674566191972782178324) (lf 1974441) (lf 1974441))) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 11879653541) (lf 119858310889516) (lf 11879653541) (lf 11879653541)) (node (lf 8634058123378647646346) (lf 936831193717538838) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194321) (lf 6125039693076896153626) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812127763) (lf 8412471988117571960860) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 7969687068957837836296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3482023) (lf 8781505953182282924068) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539877081226) (lf 8855446047466539712540) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107986125593821334) (lf 8412670162993851039802) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338139) (lf 6493920523659648335884) (lf 6510338139) (lf 6510338139)) (node (lf 3473723) (lf 7969903271426765963326) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 8855464068462118993960) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 8855464092651374805076) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857656139978) (lf 7969876226739257507860) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 139275) (lf 112159514787912) (lf 139275) (lf 139275)) (node (lf 129204361715875) (lf 7527091336166825705524) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968260804) (lf 855777395541000234) (lf 114362968260804) (lf 114362968260804)) (node (lf 679987) (lf 7674728324857902694426) (lf 679987) (lf 679987))) (node (node (lf 12147925139) (lf 8043591149838238384156) (lf 12147925139) (lf 12147925139)) (node (lf 8855234388183685070992) (lf 1026920777310076982) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 46734814781461) (lf 6272640657369000624136) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293455) (lf 8191147093527231856678) (lf 3293455) (lf 3293455))) (node (node (lf 10805813389) (lf 7527046293573482151976) (lf 10805813389) (lf 10805813389)) (node (lf 12819325083) (lf 9371972912422530613306) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612319) (lf 7231817308207136849932) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457353) (lf 7969903275824812474438) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 6863008545114027376684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356253318) (lf 9371999951612480929882) (lf 13356253318) (lf 13356253318)) (node (lf 69826572574827) (lf 7674566193072293806102) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786292748) (lf 1026919677798449204) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448523) (lf 972886379015635014) (lf 14027448523) (lf 14027448523)) (node (lf 2089207) (lf 7674593220167616217120) (lf 2089207) (lf 2089207))) (node (node (lf 819742003734659206) (lf 9371765730346996776988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388627) (lf 8855392018564662329398) (lf 12282388627) (lf 12282388627)) (node (lf 6376022087) (lf 7674638242969750470664) (lf 6376022087) (lf 6376022087)) (node (lf 3490077) (lf 8191327237512327004198) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 8633886966795087544360) (lf 14966595743) (lf 14966595743)) (node (lf 4228341807) (lf 1080980466318344264) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401054597152) (lf 7231916387398939181068) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375445))) (node (node (node (lf 9740205152082650513412) (lf 92368305455144) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2751782949) (lf 1026915279751938092) (lf 2751782949) (lf 2751782949)) (node (lf 58829979623499) (lf 9372026978707803340900) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144046262788374734) (lf 8191147084731138834454) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5436088337) (lf 16107233392) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 9371900851529957670964) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 5682263782215928414216) (lf 62128917192781) (lf 62128917192781)) (node (lf 14093884496544902398014) (lf 8191291205416773091360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 112160655638556) (lf 1269787) (lf 1269787)) (node (lf 4228309015) (lf 8855491097756464660534) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 7674737322161552801800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 7674728336952530599984) (lf 3309867) (lf 3309867))) (node (node (lf 123705863954589) (lf 9371783751342576058408) (lf 123705863954589) (lf 123705863954589)) (node (lf 1144019321196298414) (lf 1144039658134208584) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772442787) (lf 7010438369321756573716) (lf 15772442787) (lf 15772442787)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 8855392010868080934952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 128656551526476) (lf 14161633475) (lf 14161633475)) (node (lf 59930564976683) (lf 8191093040436098662420) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000833945388945089052676) (lf 100064618414134) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8634085127377715462188) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 765699905435287584) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124760752) (lf 7231844337501482516506) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013707411) (lf 9371702679952213475356) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 9372026952319524274228) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653840) (lf 7010483398720960593928) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260681) (lf 7969930278730879074340) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 8855464061865049227292) (lf 15944730714125) (lf 15944730714125)) (node (lf 450601) (lf 9371900854828492554298) (lf 450601) (lf 450601)) (node (lf 6510338079) (lf 7453151215494289850380) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 8191327250706466537534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 139649252048936) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182341) (lf 139652204838996) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071985919098699946) (lf 8781587009179482718228) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253963) (lf 125351037042695) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 8633895980591412068404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362968211596) (lf 936845487368699952) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023603) (lf 7674755346455666966554) (lf 2023603) (lf 2023603))) (node (node (lf 14295474325) (lf 8633886960198017777692) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 7305658325498614562824) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162391) (lf 7674701309857208188966) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 94569274638376) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 9371999934020294885434) (lf 105015911276699) (lf 105015911276699)) (node (lf 9371954918371161129118) (lf 6125039685380314759180) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260747) (lf 8191291226307494019142) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 1105931) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 100067101294636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 8855464099248444571744) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324303) (lf 7010501420816051503126) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 1026940571136852058) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 1144013269854912564) (lf 11879686315) (lf 11879686315)) (node (lf 13893198023) (lf 999913474338046032) (lf 13893198023) (lf 13893198023)) (node (lf 2015448) (lf 7674638256163890004000) (lf 2015448) (lf 2015448))) (node (node (lf 10805764233) (lf 9371783744745506291740) (lf 10805764233) (lf 10805764233)) (node (lf 3557187621) (lf 8412724203990356328502) (lf 3557187621) (lf 3557187621)) (node (lf 12617996333166321254422) (lf 7231979435594699227144) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 3195173) (lf 8781505956480817807402) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 7822239234749645635624) (lf 12819095703) (lf 12819095703)) (node (lf 8523341871) (lf 14630469704) (lf 8523341871) (lf 8523341871)) (node (lf 123709622460577) (lf 7969849200743446724620) (lf 123709622460577) (lf 123709622460577)) (lf 3490133))) (node (node (node (lf 11342520453) (lf 11274616843) (lf 11342520453) (lf 11342520453)) (node (lf 2751782921) (lf 1144008871808401452) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 738665113934135304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1144046262788145326) (lf 7305793441184017317910) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 11879456909) (lf 17046683659) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 8634058110177997701172) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192721) (lf 6124994647185017716744) (lf 62128917192721) (lf 62128917192721)) (node (lf 140204310257855) (lf 7305658340891777351716) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85231410240267290920763402) (lf 8265096193911231774748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307581975) (lf 954865381221662778) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844702937114) (lf 7969903241739952013320) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522861) (lf 8191246178216592326704) (lf 3522861) (lf 3522861))) (node (node (lf 123705863938193) (lf 1008898681950765096) (lf 123705863938193) (lf 123705863938193)) (node (lf 9371806279240076607646) (lf 1080992560946430024) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13134604257418382426180) (lf 6272586620770541846548) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1144006672785145896) (lf 2885984291) (lf 2885984291)) (node (lf 175926021586976) (lf 116561923440716) (lf 175926021586976) (lf 175926021586976)) (node (lf 15369789637) (lf 6051252713483388846100) (lf 15369789637) (lf 15369789637))) (node (node (lf 221195) (lf 11543830572) (lf 221195) (lf 221195)) (node (lf 97318121824421) (lf 8855355984270085161004) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206375243971) (lf 666609718919331852) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856716849) (lf 7969885235038023893014) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879587985) (lf 6715371533333206204444) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 8855446060660679245876) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 7674521149379438624776) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203706269886) (lf 7305703376888051138596) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120409073885339) (lf 8265123215508996046876) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 1144016568389795898) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 8781623031379431981064) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 7674728344649111994430) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 8412724196293774934056) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 8265123246295321624660) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261609002) (lf 7674638249566820237332) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552835717) (lf 1144014370239397942) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 9371972904725949218860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124497688531386380) (lf 792723702625468452) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974931) (lf 7969759136447480545306) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 7583703081) (lf 102266795671606) (lf 7583703081) (lf 7583703081)) (node (lf 14698586323) (lf 6272631650169745866760) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 7674611237864660615206) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305586188) (lf 8855491083462813499420) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 32439015923739) (lf 8412724206189379584058) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 7010438364923710062604) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162439) (lf 8191246189211708604484) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 7822230229749414133804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 123159932829786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584194661) (lf 7674539171474529533974) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187975) (lf 128652189450312) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8412553066105004310580) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 972881980969123902) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 6125057710773940551712) (lf 958565) (lf 958565))) (node (node (lf 117110136283269) (lf 7527091322972686172188) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959840787) (lf 8855355989767643299894) (lf 3959840787) (lf 3959840787)) (node (lf 118761551708356) (lf 8781397851398063046664) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244315) (lf 7674728331454972461094) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 6862999535715749363752) (lf 6375596059) (lf 6375596059)) (node (lf 1532061) (lf 1080976068271767624) (lf 1532061) (lf 1532061)) (node (lf 53332690018337) (lf 7305631306099873546252) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440973) (lf 8191327257303536304202) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1237127) (lf 1026906486276390940) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 7822257251347178405932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852101) (lf 8855491120846208843872) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735787) (lf 7969741119849947774998) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214731789) (lf 15033171979) (lf 2214731789) (lf 2214731789)) (node (lf 11879686309) (lf 8855355988668131672116) (lf 11879686309) (lf 11879686309)) (node (lf 16040845519) (lf 5903588682303826657288) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 7674701306558673305632) (lf 1007725) (lf 1007725))) (node (node (lf 14563844233) (lf 1026906483658915868) (lf 14563844233) (lf 14563844233)) (node (lf 99517816152213) (lf 125356540198966) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 8781505937789120135176) (lf 6510288969) (lf 6510288969)) (node (lf 3227943) (lf 7231979457584931782704) (lf 3227943) (lf 3227943))) (node (node (lf 53328528793629) (lf 8855256902879259574312) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015911309471) (lf 15033172040) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709555343520) (lf 7674737324360576057356) (lf 123709555343520) (lf 123709555343520)) (lf 3490135)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 8633995053186144632872) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 8412724216084984234060) (lf 13356277955) (lf 13356277955)) (node (lf 1974501) (lf 7010483405318030360596) (lf 1974501) (lf 1974501))) (node (node (lf 1269899) (lf 98960878764039) (lf 1269899) (lf 1269899)) (node (lf 11879653543) (lf 8634031084182186917932) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 882786899080019988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510795824) (lf 8191291199919214952470) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 7822176177757792567324) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8855464075059188760628) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 6493947543058389352456) (lf 132505178579089) (lf 132505178579089)) (node (lf 3252619) (lf 7231979450987862016036) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 8412724189696705167388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855784546461073558) (lf 8855355991966666555450) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410617757850) (lf 6051198665889813790732) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309881) (lf 7969885257028256448574) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 9371954888128416448552) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042021381) (lf 8634085149367948017748) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407411962059) (lf 8781505944386189901844) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046280383705464964) (lf 1053944576715079738) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 8855491092258906521644) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082829) (lf 855775196517744678) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 7231979445490303877146) (lf 1007667) (lf 1007667))) (node (node (lf 46731190509573) (lf 810733699665920028) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030800529) (lf 954863182198407222) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569875) (lf 7674584199774221926408) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 7453277330577507614758) (lf 3211535) (lf 3211535))) (node (node (lf 10537361549) (lf 6715389554328785485864) (lf 10537361549) (lf 10537361549)) (node (lf 11585104749883086422042) (lf 125356808634426) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 6125012663782550487052) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342663) (lf 8191327254005001420868) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8633886968994110799916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027628456416746422278) (lf 9371972930014716657754) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315693613) (lf 7010483406417541988374) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 1026932874287022156) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 954862082686779444) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 936856482484977732) (lf 6375989319) (lf 6375989319)) (node (lf 1040503) (lf 7010510433512864399392) (lf 1040503) (lf 1040503))) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 8412670160794827784246) (lf 12148170899) (lf 12148170899)) (node (lf 6376071239) (lf 7231916385199915925512) (lf 6376071239) (lf 6376071239)) (node (lf 3391773) (lf 8191246172719034187814) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 8264952085320225423400) (lf 10805829787) (lf 10805829787)) (node (lf 102266662387868) (lf 1026937269984591944) (lf 102266662387868) (lf 102266662387868)) (node (lf 1585320401457315872) (lf 7969741114352389636108) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178833))) (node (node (node (lf 9740061023700435124228) (lf 819747500218302504) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819750800901554310) (lf 954857684640268332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101460473106039095364) (lf 139653278580836) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203907735727) (lf 7231916392896497319958) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473609) (lf 15301959780) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 116560312827956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 7305541231908302716936) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438225983) (lf 7305793446681575456800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118757323341960) (lf 1144000075715379228) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691405351) (lf 128655075131446) (lf 3691405351) (lf 3691405351)) (node (lf 1777877) (lf 8191237149027105013768) (lf 1777877) (lf 1777877)) (node (lf 3162411) (lf 8191210149419573297200) (lf 3162411) (lf 3162411))) (node (node (lf 6509830173) (lf 8264979106917989695528) (lf 6509830173) (lf 6509830173)) (node (lf 140200551833775) (lf 15301640264) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789635) (lf 8191327223218675843084) (lf 15369789635) (lf 15369789635)) (lf 3473755)))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 8412670153098246389800) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 8634103159368411021388) (lf 13624729795) (lf 13624729795)) (node (lf 16107995304) (lf 7231862348601457147924) (lf 16107995304) (lf 16107995304))) (node (node (lf 42333143965709) (lf 12080021515) (lf 42333143965709) (lf 42333143965709)) (node (lf 11342749833) (lf 8634058105779951190060) (lf 11342749833) (lf 11342749833)) (node (lf 8634058124478159274122) (lf 765696607303057434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194289) (lf 6272613645666841002010) (lf 16175194289) (lf 16175194289))) (node (node (lf 3422740499) (lf 92369446043676) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 139650057355316) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 6051252706886319079432) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3178761) (lf 7969876235535350530084) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 9371954881531346681884) (lf 1286173) (lf 1286173)) (node (lf 1107989974220062870) (lf 116560715481146) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701915) (lf 7010429357724455305228) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506491) (lf 7969930293024530235454) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3506547) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 9371972902526925963304) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 9371972926716181774420) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857656139946) (lf 7674737328758622568468) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 253969) (lf 119856096297032) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 7822239241346715402292) (lf 129205167055019) (lf 129205167055019)) (node (lf 936861435992506508) (lf 882798993707925546) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111830139851395718072385586) (lf 7674737332057157451802) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408787) (lf 8264952078723155656732) (lf 14295408787) (lf 14295408787)) (node (lf 1080961229026328720) (lf 12214403126) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 6494001586253917896712) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 8781442903887011250214) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 7822194198753371848744) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12550824107) (lf 131953878499386) (lf 12550824107) (lf 12550824107)) (node (lf 1144037465621479630) (lf 7305604284502109274124) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162443) (lf 8191264204709729747014) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 10846892702916925472774) (lf 819749695013699628) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13826056326) (lf 9372026973210245202010) (lf 13826056326) (lf 13826056326)) (node (lf 62129856929839) (lf 8191075027137100775446) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433735) (lf 14227767307) (lf 1433735) (lf 1433735)) (node (lf 11068532857727317475340) (lf 12080185396) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448519) (lf 972886379418288198) (lf 14027448519) (lf 14027448519)) (node (lf 2023607) (lf 7010555469509138186272) (lf 2023607) (lf 2023607))) (node (node (lf 10805764245) (lf 7822257242551085383708) (lf 10805764245) (lf 10805764245)) (node (lf 12550824099) (lf 9371900852629469298742) (lf 12550824099) (lf 12550824099)) (node (lf 7986733127) (lf 7969786148149640167432) (lf 7986733127) (lf 7986733127)) (node (lf 3522845) (lf 7969786166841337839658) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 9371756729744811786280) (lf 10671579287) (lf 10671579287)) (node (lf 4228341791) (lf 1144030862041055304) (lf 4228341791) (lf 4228341791)) (node (lf 123710025179345) (lf 7969786150348663422988) (lf 123710025179345) (lf 123710025179345)) (lf 3391829))) (node (node (node (lf 9740205152083120300038) (lf 1008898684836642856) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 22542605918217) (lf 11543314476) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 131957099724906) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144046262788374702) (lf 7305766419586253045782) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5436219409) (lf 16107044875) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 8265123228703135580212) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 5903624711100845686792) (lf 62128917192777) (lf 62128917192777)) (node (lf 14093884496544365527102) (lf 8781650066171335786528) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738724379) (lf 8633995046589074866204) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691307031) (lf 9371999931821271629878) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 7969885227341442498568) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326251) (lf 7969876242132420296752) (lf 3326251) (lf 3326251))) (node (node (lf 15100813471) (lf 918826688061177896) (lf 15100813471) (lf 15100813471)) (node (lf 1144019321196298398) (lf 15704342600) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1053967672365564066) (lf 7674521155976508391444) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 9371900844932887904296) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 131955086458956) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801067) (lf 7010510426915794632724) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 8855446056262632734764) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 792721503199559712) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 7305631313796454940698) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 6641602571436743295004) (lf 14161191059) (lf 14161191059)) (node (lf 3288719405) (lf 837769591081353270) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 7231844327605877866504) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 8191327236412815376420) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 9371972895929856196636) (lf 18143888187405) (lf 18143888187405)) (node (lf 434217) (lf 8412697184591615311930) (lf 434217) (lf 434217)) (node (lf 8523604059) (lf 7674512144379207122956) (lf 8523604059) (lf 8523604059)) (node (lf 3408193) (lf 8781623061066245931070) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130181) (lf 9371999924124690235432) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276964839618) (lf 8855491114249139077204) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584194667) (lf 8191327227616722354196) (lf 7584194667) (lf 7584194667))) (node (node (lf 647199) (lf 125353386082376) (lf 647199) (lf 647199)) (node (lf 8633913991695816810634) (lf 9371765743541136310324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 936845487771353136) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7969903251635556663322) (lf 1859795) (lf 1859795))) (node (node (lf 12147925125) (lf 8855247889082935050268) (lf 12147925125) (lf 12147925125)) (node (lf 3691421747) (lf 8265060179407863906358) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486509076) (lf 7453232278088559411208) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227927) (lf 7969849215037097885734) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 8633850937998068514856) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 954875276826345544) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621381278) (lf 6272613637970259607564) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293515) (lf 8781587036667273412678) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 756690508633669660) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 8633895976193365557292) (lf 96218610196643) (lf 96218610196643)) (node (lf 40136939708425) (lf 9371972933313251541088) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666798638) (lf 6494001593950499291158) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695919) (lf 14630469643) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 7822338320538517733428) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1071971068376105040) (lf 14966972619) (lf 14966972619)) (node (lf 1040507) (lf 7969786161343779700768) (lf 1040507) (lf 1040507))) (node (node (lf 14563942551) (lf 918820090991411228) (lf 14563942551) (lf 14563942551)) (node (lf 3557072917) (lf 123157516910646) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856315781142) (lf 7305766411889671651336) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3227941) (lf 7674728333653995716650) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 8264961092519480180776) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705591) (lf 1053962166686400584) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958062288) (lf 8781505939988143390732) (lf 123709958062288) (lf 123709958062288)) (lf 3539285))) (node (node (node (lf 11342585993) (lf 11275427880) (lf 11342585993) (lf 11342585993)) (node (lf 3288670245) (lf 7822338316140471222316) (lf 3288670245) (lf 3288670245)) (node (lf 113813212455107) (lf 792708309462679560) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144045712696787118) (lf 7674728322658879438870) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14026940557) (lf 1080992562758418538) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 9371927873127721943092) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 6493929528659879837704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773386943) (lf 7674593222366639472676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590831888008332066826) (lf 8412670146501176623132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 65425170161703) (lf 981886979388538938) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696388194831515674) (lf 7969930263337716285448) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211569) (lf 7969930285327948841008) (lf 3211569) (lf 3211569))) (node (node (lf 15100813457) (lf 1026913080728682536) (lf 15100813457) (lf 15100813457)) (node (lf 516145) (lf 1144042956669141064) (lf 516145) (lf 516145)) (node (lf 13134604257418382426148) (lf 7010456383720266088468) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3473761))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 7822338313941447966760) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 8634031101774372962380) (lf 4765294659) (lf 4765294659)) (node (lf 15369789605) (lf 6125039689778361270292) (lf 15369789605) (lf 15369789605))) (node (node (lf 352267) (lf 11543085067) (lf 352267) (lf 352267)) (node (lf 92919941079177) (lf 8265096202707324796972) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314784459) (lf 765688910319009804) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722499121) (lf 8191246163922941165590) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14027071633) (lf 6862945485923151052828) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 9371954894725486215220) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 7969669054559328321544) (lf 132506252353743) (lf 132506252353743)) (node (lf 1148553160883421374) (lf 7674638258362913259556) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120409073901723) (lf 8412697168098940895260) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 7822338323837052616762) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244874) (lf 5534689831825006821388) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522869) (lf 7969876249829001691198) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 123156577386536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 119860995244116) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261412394) (lf 7969786154746709934100) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552966797) (lf 102263910105146) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532266470469812234) (lf 128654404042796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249124496039062568972) (lf 882795695173042212) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974899) (lf 7231916395095520575514) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 94568469331996) (lf 14161240211) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 8633913996089433210934) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 6493992579054663139336) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 7010555472807673069606) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 9371999917527620468764) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957909034) (lf 8634085135074296856634) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195727) (lf 7305586270103599759372) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 8781541999571487998020) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 8264952087519248678956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276964839556) (lf 8855446081551400173658) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584194637) (lf 7969687076654419230742) (lf 7584194637) (lf 7584194637))) (node (node (lf 1302673) (lf 131948912115719) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 102266661453876) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 999903578733396030) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 6493992592248802672672) (lf 958549) (lf 958549))) (node (node (lf 7822230220957683957892) (lf 7822239228152575868956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 9371864823832450269238) (lf 12282405043) (lf 12282405043)) (node (lf 118761551708308) (lf 6494019600652427411464) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277083) (lf 8191237165519779430438) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 810740296735686696) (lf 4228112407) (lf 4228112407)) (node (lf 1482925) (lf 1144026463994478664) (lf 1482925) (lf 1482925)) (node (lf 53332689952801) (lf 7674566187574735667212) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457357) (lf 8191327260602071187536) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 10469212171) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 8633913990591875072044) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535120437257) (lf 9372026976508780085344) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090831) (lf 8191102048734865047574) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473613) (lf 15033524320) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 8043735278220454035508) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 6051162634893771505672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958573) (lf 7969849211738563002400) (lf 958573) (lf 958573))) (node (node (lf 14563942537) (lf 10469572636) (lf 14563942537) (lf 14563942537)) (node (lf 12148056213) (lf 8634103147273783115830) (lf 12148056213) (lf 12148056213)) (node (lf 53332287332425) (lf 7305793433487435923464) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 7305766433879904206896) (lf 3260711) (lf 3260711))) (node (node (lf 6509830175) (lf 9371765736944066543656) (lf 6509830175) (lf 6509830175)) (node (lf 140200551866551) (lf 1053965465221333064) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859683) (lf 7969885229540465754124) (lf 1859683) (lf 1859683)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 8855355982071061905448) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 123158993305676) (lf 13624713411) (lf 13624713411)) (node (lf 16175112361) (lf 7231844334202947633172) (lf 16175112361) (lf 16175112361))) (node (node (lf 1400971) (lf 98965106786356) (lf 1400971) (lf 1400971)) (node (lf 11342766217) (lf 8855392013067104190508) (lf 11342766217) (lf 11342766217)) (node (lf 8634004080183119200394) (lf 855766400424722454) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792661942320) (lf 8191327228716233981974) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1543675923) (lf 8043537106642709839900) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 9371972909123995729972) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 7305604282303086018568) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260675) (lf 7969849213937586257956) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539944263818) (lf 123155772080156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974220161190) (lf 9371864826031473524794) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999919527894007962) (lf 6124985642184786214924) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359035) (lf 8191246185913173721150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3506545) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 125355600674856) (lf 125905424130211) (lf 125905424130211)) (node (lf 117111747289283) (lf 125358553464916) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411962027) (lf 7305793440084505690132) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046286980976582794) (lf 1080966174210916410) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 9371999926323713490988) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 855775196920397862) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 7969849208440028119066) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 7527082315773431414812) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 981884780365283382) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 981901281160872082) (lf 7969732104954111623176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244303) (lf 7674638259462424887334) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 6862963506918730334248) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325107) (lf 8634103149472806371386) (lf 12819325107) (lf 12819325107)) (node (lf 140202833862815) (lf 6272586616372495335436) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408201) (lf 8781623064364780814404) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 8855247897879028072492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 113263053914246) (lf 131956025983066) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315497005) (lf 7231844335302459260950) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 13690830859) (lf 1433739) (lf 1433739)) (node (lf 59926672416805) (lf 981883680853655604) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 936856482887630916) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 7231871362397781671968) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159251) (lf 8633895967397272535068) (lf 12282159251) (lf 12282159251)) (node (lf 12550856883) (lf 116560447045686) (lf 12550856883) (lf 12550856883)) (node (lf 6376071191) (lf 7305703361494888349704) (lf 6376071191) (lf 6376071191)) (node (lf 3440925) (lf 7969930279830390702118) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 8412526037910170271784) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 14227767368) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 7453250294686092181516) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244369))) (node (node (node (lf 9740205138888510980100) (lf 837761898996252712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1384489) (lf 981879282807144492) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039078920) (lf 8855491123045232099428) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203773485263) (lf 7305703369191469744150) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957257) (lf 1144039658738401380) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 8634031088580233429044) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 7674476113383164837896) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884496544902529118) (lf 7674728328156437577760) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118757994446984) (lf 8265060165114212745244) (lf 118757994446984) (lf 118757994446984)) (node (lf 3691405335) (lf 131953610063926) (lf 3691405335) (lf 3691405335)) (node (lf 1843417) (lf 8781532959386884407304) (lf 1843417) (lf 1843417)) (node (lf 3195179) (lf 8781505959779352690736) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164884652048) (lf 102265856147496) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551833759) (lf 1053967664244621384) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789603) (lf 8781623033578455236620) (lf 15369789603) (lf 15369789603)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 116559507521576) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8855464088253328293964) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 7305649324896429572116) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 1144013270459334708) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653513) (lf 8412724198492798189612) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 882790197614903322) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 6493974574551758274586) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 8633832917002489233436) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 8855491096656953032756) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906966672) (lf 6125039683181291503624) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 125354795368476) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 8634031091878768312378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 7231790286609372577804) (lf 6510338127) (lf 6510338127)) (node (lf 3522875) (lf 8191291221909447508030) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 128654135607336) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 128657088397396) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857655943338) (lf 7969885233938512265236) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385041) (lf 123151745351687) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 8412535051706494795828) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968260748) (lf 882802292242808880) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023651) (lf 7969885237237047148570) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 8412526031313100505116) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026295952) (lf 1080963973643829302) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308436063486623812) (lf 7010510420318724866056) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195157) (lf 7231979452087373643814) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 8264916056523206393896) (lf 1302559) (lf 1302559)) (node (lf 12550824091) (lf 139650460008506) (lf 12550824091) (lf 12550824091)) (node (lf 1008928926708908190) (lf 7674539165976971395084) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 8781560015069509140550) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 10846928731713944436742) (lf 7527091331768779194412) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 113263053914246) (lf 125359358771296) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826572574799) (lf 6125057705276382412822) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695879) (lf 14228217940) (lf 1695879) (lf 1695879)) (node (lf 11068532859376786243596) (lf 1053941275965325364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966989007) (lf 936859781019861066) (lf 14966989007) (lf 14966989007)) (node (lf 17114783927) (lf 7231916398394055458848) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659209) (lf 8412553052910864777244) (lf 10134659209) (lf 10134659209)) (node (lf 12550824083) (lf 119858981978166) (lf 12550824083) (lf 12550824083)) (node (lf 6375923735) (lf 8191147077034557440008) (lf 6375923735) (lf 6375923735)) (node (lf 3211553) (lf 8781442906086034505770) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 6863008542915004121128) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 1008926169741606984) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179297) (lf 7231979437793722482700) (lf 123710025179297) (lf 123710025179297)) (lf 3424597))) (node (node (node (lf 9731907717) (lf 1026913083346157608) (lf 9731907717) (lf 9731907717)) (node (lf 3288670247) (lf 1053936877918814252) (lf 3288670247) (lf 3288670247)) (node (lf 99740291179273090748661770) (lf 139653681234026) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 7969849206241004863510) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 9731940489) (lf 16107266160) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 8412697181293080428596) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 5903633718300100444168) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310388959) (lf 6494001601647080685604) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738740763) (lf 8855355975473992138780) (lf 50031738740763) (lf 50031738740763)) (node (lf 7986405399) (lf 9372026953419035902006) (lf 7986405399) (lf 7986405399)) (node (lf 12765696389844703002698) (lf 8191246156226359771144) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3440941) (lf 7674737344151785357360) (lf 3440941) (lf 3440941))) (node (node (lf 10805813393) (lf 954855485617012776) (lf 10805813393) (lf 10805813393)) (node (lf 1144019321196232862) (lf 16107044936) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 6051225691885624573972) (lf 1876069) (lf 1876069)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 8265123222106065813544) (lf 29140078370853) (lf 29140078370853)) (node (lf 8338874188302428700867) (lf 8855491109851092566092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 6494019607249497178132) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95117487743109) (lf 12214255627) (lf 95117487743109) (lf 95117487743109)) (node (lf 32438613270563) (lf 125355869110316) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388872717) (lf 792721503602212896) (lf 44535388872717) (lf 44535388872717)) (node (lf 958515) (lf 7674566195271317061658) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 774704902646890524) (lf 10403111059) (lf 10403111059)) (node (lf 3288703017) (lf 7822257256844736544822) (lf 3288703017) (lf 3288703017)) (node (lf 696403) (lf 7305631303900850290696) (lf 696403) (lf 696403)) (node (lf 3326217) (lf 8781623046772594769956) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635348) (lf 128653330300956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 171527438237736) (lf 8634058113476532584506) (lf 171527438237736) (lf 171527438237736)) (node (lf 6376087583) (lf 7969660049559096819724) (lf 6376087583) (lf 6376087583)) (node (lf 3473729) (lf 8781650082664010203198) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 6715425585324827770924) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284410613892) (lf 9371999948313946046548) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315742821) (lf 5903651740395191353366) (lf 7315742821) (lf 7315742821))) (node (node (lf 647215) (lf 125353654517832) (lf 647215) (lf 647215)) (node (lf 8633913990596238000266) (lf 837768491569725492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 1071953476190060592) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 8191291202118238208026) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 9371756723147742019612) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 8412634131997808754742) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 7674593206973476683784) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 8191210143922015158310) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 8855211866882985787432) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 1026932871938015304) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144036915530023070) (lf 6493974566855176880140) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3342667) (lf 8191327255104513048646) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 8855256905078282829868) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933703852103) (lf 128657893703776) (lf 48933703852103) (lf 48933703852103)) (node (lf 110621361578709332567638062) (lf 7010510428015306260502) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7600842271574581133446) (lf 1026943869403299936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11611234469) (lf 8412634130898297126964) (lf 11611234469) (lf 11611234469)) (node (lf 16040714443) (lf 1071978764957499486) (lf 16040714443) (lf 16040714443)) (node (lf 1007723) (lf 8191147090228696973344) (lf 1007723) (lf 1007723))) (node (node (lf 14563860617) (lf 954848888547246108) (lf 14563860617) (lf 14563860617)) (node (lf 11363716796102272647188) (lf 8634085132875273601078) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 7674701293364533772296) (lf 1777753) (lf 1777753)) (node (lf 3309861) (lf 7674737340853250474026) (lf 3309861) (lf 3309861))) (node (node (lf 14966841503) (lf 8412535045109425029160) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705567) (lf 1080983764853276744) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958062240) (lf 7674728317161321299980) (lf 123709958062240) (lf 123709958062240)) (lf 3359063))) (node (node (node (lf 756683911430455428) (lf 1053934681110429736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 8412634126500250615852) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 855758703843328008) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 7969876227838769135638) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 1144042957541720170) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 8412724202890844700724) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 7010438362724686807048) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204243271902) (lf 7969741127546529169444) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 1008908577555415098) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 8191291192222633558024) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 8191327243009885143088) (lf 3309873) (lf 3309873))) (node (node (lf 1008894837821505680) (lf 11274879016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 516129) (lf 1144046255204073544) (lf 516129) (lf 516129)) (node (lf 13134604253569890156580) (lf 7231817312605183361044) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p32133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99a135c06704d50b0604782c08573023c15c42bb811e0aea15ec08f05793f5e0478fdc857f023c15f415380ca054a055c08b015502a604580a8815f022c0574455811a3f5a0c6c08d0319062e046818a832302340c8445380d2114a227c06908a9105620a844ea203040c7fd4fcf80ce3f3a87fc317214143f62f880308ef320b43bc509b81da426a87dc0f901160bac05450b58386017c1bd90b488a3007c0168450a1eb09e487a50f98cca1c1287bc1070a2943d607687689aa309dc6a850f3838243c61ba87689aa309ec6a847bf8f361efa877c10f029943b60168444a1d700b400c844280ff018c03f50e9823200c27fec0491ff9439e10482488edf1dbc1544fdf811e3f7a398c3110cf915d62ba8fe081831cc4060494182121cf626b80de8e431c8404e472f87b22502395c29700fd155602d80c100b61cac397883b106e1c5439e806d029a09bc1b582648aa715542a98fe08f4b1e9438a50e58816432a83dd07b0181418617c9060a1c7042487047b7907a1eda870c08f060a037a248c0910921437e19580de892b024424a50dd80ce0c1c06f50db8b82140286cc37b0ed1435e0658336a1ab00d404e50d1897e016c20590d0a1a7016c868c4610899433686680c0a19f1f3427f50cd8e5e1c6403847358e6a0302865c61f08f5432639580c0a0c7418c12a49d787ae275a863c699066d431602d8275007201b2861c0eb04f20bcc3b4506d8cfe0cda3b4c05b21021fd43b48253001e0014836508180b61c743a09080a0f741ec12c4799903e1e62860c699066542fe161832ea0df41f43a2470b80260304837870a8ee71fd43b950bd83b60e3a3d6c79b0f5942ee34a83368e431c84060472d8e5a030239bc737026142e6063832ea16f1c6439250b582260532151c3a3054542ce29185930af1416e033905aa1630c241fb50af810e0a8a3c8c8430f2142b60318047020201fa394c7730fea1ca2855c0fb05ce0cba84bc08b01f60b9c84b50a9860e099282dc30720b5429e42887e990861fa2399c733018142963f2880110ad1f5642187d4a14709841c746f38d9a166437941af81f206ba39bc737107a1c5a850c4d901bd417607b905ca13f0a943b7c0c120de1dba3b6c83b0ed94276103825a8ecb20dc3b24719906e1c6284dc05f04f2426a3c7c84f0f1d1df63b7877d064d426e01b806c8e4720f43914fe18d6a1ba47f08830a1331bcc426c6e91fc2213284bc04f0151425641e876ea0f741ec3b2508980be4222849c1b90332030404d87218e5620ec390505d8116011405447618ca6268a388c65315511c263b087690e121c4438a87ab20b9424639780c0a0bb4174038508f8182113439787a9906e1ea2846c7690fea1eaa845c4dd0b7d42261038254a10f0174842c03501c641d2841c11320f11c3602e80ed05060304395872f0e121c3438a873d210301b4001814c9ff701247fd477d907a1df283fc09109a6037a83cd079018141f641b873ca0f720dc39750798e6240640a6477f8e221dfa82ec007089906be04581af20b91cee41d873aa0ef017401c80eb20eb01b482fc0c120be1c523a3c81f0e8d41a68348760a0e707040a6507190761d823a1c83d0e851e9641d87a4a0df20f4396418f811a063a39fc73f103e1d9a836c14d00da41ae39d906990761c52127c08f049d40460489010a0cf1c443b4506590a2204e4218812a0c71da406087110e65093e18782bc848f091c00d824ea0c3081c129505f90761caa82ec04d0151416e1048264a0b3019c189820904cd415e42a882b8d161c4e389882aa0ab012c7f9505389d212ca0c9c08d0325414627085be87eb13842ee43f387ea03641f9504f84260854361504d82ea067a3c0c8430f01412e309832ea093077c1fb904781ba16f281cc6e90b9e40e442050458daa1b6a821c20d006141062e686c70a3e1fec3eb8538a07f0c94551503d8d9e1bca81dc7d52073210c3fc50378276151a3c1c6dd0de5083e374820f0f0520ce41986b4a06b143434d47d790721f5a819c6d30e0140c63e987e7909e1f9a817c105065d1f7e42787dea05b40a4361502b90721e0a814c02b005a17d2813c21906220aea812c30f0571408e18682ba904b121c259451b8dba1bbc344884d109e2092288c5110196146a810c6c70ac6147c29b501f803200b421f4de19bc20b347ba501d84160b7c15c4ff5882a3fd280dc09109b6105424a445780d2115a80cc81f0e7d405e06880d700614056362860320271ba4404820f90722112106c20d041e1b0a227c06909b6113a808c4dd0929403e27280dea01b0474297500b83a616da804c02d0822104c0a383650d85401e36986daa00b1764801c4d70a31400619b8fff81b207fa7fec06302020a4403f4ffb80c60a5403f4ff9820a0cd27fbc30b0cf53fd604884db09193fb6048840f1fd916e6034840d08a116d62dc80db0b693fce031810300fd3fc60e985d909ae16ea7f7c0631fd53fb625584d309193fae26a844e9fd3090c11980309fcf1b8423986411fcb15dc7f1c6e90fce3f86427883e9fbf0c4415e4fdd84220ae2403c843100d0b4616886e90ef220b44234fdb909e21327ecc56f0db53f5e093818c9fab149c29480309fa7192419186909fa31b8c1a083d1074d3f3e108830d04d93f3637085930a4615da7e5c64709413f26191864905a1) (ReplayFast.packedGroup 6 0x199431986ff23021c028c7c69f0da6463c47583c3110e190c32488f111ea17ac332863507621c028c7c69f0c9a0f0c4434751a3161a7c3a888eb0c9a0f2c44351818b220f3c24383ab11ba1e543f7857a8ea31d4446a869f010a022404383c907962254443833f0c9e190c32483ad119e23c447a87950bd619943f7863322f2121c46e47518d3e1b4c1e583c5110e193c32686430c92233c47588f111ea10d42f586650c161c0431a830f20091a7e34f88ab0106021c8c083c307821d4444388950ef20b54169821f044a0c8c43d88eb0c1e23d234fc085010e463c34f86c9075a22543ca83c90ea6460c433518f8dc60214043883f0dd21e3c3aa83ad23060cfc433918d879222528c5c3c5115546260428087078a0eac45551879156225419f83aca30b022404184f30949460e042808322fd46060428083078a219c8bfc1ed034145f626b850f01bd45ee04480870ca2199431388f0a2f314842be517780be1eac3d490672122002c12a5175811603e406f517380a202aa1f0c3a307c145c62488495081e12ea724ce491d6307048b84e499c92390c0e48eb09c93071c0e181cb1c9144d60839134a2e307140e18e788f4b11343d28070a2df074c083873ca2db067404c516b8076117422687a500dd45a602280aa8d2f0c2c34b84d90ced459e0ea811f031511562c08454a1830a4c860516586e605328b1c1250692062a89dc101009644ea8b0c1c706f60532846c0ed04f20be4103908ca2bf182422041a7823207340d3818aa2bb062c0c781270b0d1df616282050ef9456e06e8514a1fb17cc87e515986120cd28abc6d70dfd106620c84170d851dbe04382fb07461dba8aac37b216a1cfc129515384f641828a8d099087d453e33586fea29b080c862906904a5452e2718456a18f0424863420f841e0d7a8a4c06503b6037a8a3c71f0fa214028a2c66f0dfd450e1ba814ca283005c03f513f8cca18da859c2f9040e021c02f90910e661d943b990b2a27b1e2c1cf513b852e01fa89cc37120c144de06e8512a26b17640ff51338d321462898c1df07e144be17480a882f70e8c0e1817aa25b0c240ef8940a01f077c80746678cce037a895c11702a543fe01b806c8eaf076c03290fe83df07bc04d87230ead44a6024807ea24f42642215113a2260e9a88dc4e52235449627085b8a2470e241c086c2a01f0c5c807512189c2113a39cc5eb0c7104c604c81310e721c9288fc37520e61cfc12c511d89c2115a88dc6fd221544661ba9072a22f181c3615115867e0e9a889c78f107d44460178440a21f11ac03a510d841a0922867c801219d442e18b867aa2130dac1f85103a2060fc2846c2c7006a4232859c25321660aa2883c20d0499441638c8070a0c7418c3b85103862e1bfa87dc407089943be3d086e88efb0bc43be82a4a1cb191440d41b3836602a286ac6fd062e0fe2869c3752197418439f9072a1931f9c2bb50c381ee01fa859c36b07420fc284ec40d0885426620984110d85424e036906b20e5423615287710e3201b2843c84d0ddd41ee42290778ffe172a831c76520c10e5602781b321f50e361c686bb072940f6846844c8aab019c2aa472181061c82804c05f20c5400602f907a9f971b7484c484f81ca424a425c05520111c260308708909306ec83b48478106421a151c0870545210e04490ca90830224872483d80c2427241dc105200120e60dd90ee8e5701a439548378376430a419c4c121a520b604190d490471b7481e407180b601c2036c05b00d901ce02d807280df016c037407580b601d2315c6df0c55189e36f86268c531b7c31446258dbe1892311c6df0c4515ee370857a8aef1b842bb45ff8d8a17fa300c6c50c0105ee042817a84a7017c129409d81060272153c087054d0a9604382a482fb02140be417f810a05fa226c06108990266041809888ef022423b425780be095a12dc05f04b5095602f825484b3017c12c414d80ba053223ac08908e911e604484788137020c04d482189e63f2a1afc6c906bd14f6363853c8a771b1c29d45398d8e14e2154c087055111ee044847a8ddf1b7437743a78dc60e9a2bec6e10af915e63708578875b1b8c1d643ab8dc60eaa1d4c6e3075114de36385368de31b7437846f58dba1bd2301c6c50c0517ee36285fa8bfb1b142fe481f907220ca3f1c8390fc51ec641c87b0901320e4404481b908621023e1c8430f851d36421874c8ebb20dc3ae4739906e1ce2400c83b21911ed641d881a8f4720ec3da47a18f461e823cbc7a30f2d1e1e3d187868ef71e8c3bd47558f461d523ffc8010ffd1fbe40087ee8fcb20043f247db90021f6a3e4c8010f911d4e4008752902f20b440b47c7905a1f1a3d9c82d0f65202e416880a8e1f213c3874811909e20423cdc79b10451f463cd87d08feb1fd4410478d8fea1e323afc7f50ebd1fce40f87f28f17207c3c5475b907a1d6a374c84b0dd1211642486e890832104374483f907e1ba241ac8470dd120c642286e88d6b20d435a470f90621ad2009c70f0025418602f9060a0e7044c02e9072a153019c85450278dc242ca379c6dd0de540960479026a047023c811501d811e4092802c08f20393fae0348fea9fbb041c802448d81221232058c08b016102b604580ac84cb019c132448f8122123a249c091092509b6033826c84d3019c134426780ce)) (q (ReplayFast.packedGroup 6 0x19e2461c2f1040a0b1415248ab81ba032c44fc267003601fa44ac1d5023e054a3f6c1d7077a0c3c1f843398fde215c3f688170ca6188c35186ee86630ce40648330910f0a843298f5a90f73f6c377486786e6399240cc51f0ac214e216ac51f05a9200e2cc86f30f9717343e0c7ff10ad0b562b086f30a721f5c42941438232062a040c7cb11aa050c040856f11c9020616a88672306157c04088fb0e9e1d543eb87e31006230c2cc851f20421f042e547cb8ada050a3e2c74d0ff11f062af808111f61b342ac845911851e4e292854485ab0214041808707960f241e28887112a22ac19f83ad0f261de48d2881905aa23d4112860d11d51dde18890048e9715a48c7444789ca19ea0a1c1430e9604ac46186db0d72151446a851f0ac61b1c8c08539110e46948d041fba33a15120a1c143110e0f1c44a83990db61b5444f41ad901220520a1c74b028606b446a91a50842230c2b1874b02561b1c8d0853c835b1084095843511d606b40a08894835b19340418087044a0b543bb902b10120d7c358860082871d2c46784470f8a10840448083094e1f043e5878f0eaa1dec0a1843311d607ec09580850106021c0d182d510ce08948d141438842020c04488cf0e96111c3e284a70f961dec3aa87c10f1e01540958085010e11040d6888703460b544338143112a087c308887aa347050c44a47c58c8e192c8d14447919e10844618089010623543e284a70c9e4604443443d887a007422351ab906a1c4c34851a981fa02b28d3c051095e103c21f474ba33e23543a59181110e46963268649234723ac30688f4a303021404181ad07960f1c8c0474b9186467c46a86c7010223ec36e851f0ac6468429b8539084210a447588350d8e020447d86dd0106021c3bc86e90f2e1d2c0d68867110e04bc16a8895043a0da435f860aa343020447d86dd10b5467e2a3919d8d721b6a8c7c5250a8d46363ea88070bf61abc29b518b8a4a15228c4c7c30ff1461e11d83688c5320d440b8628a2f70d1c1b450df890e163264ac4350c1523c628485e491bb14e442dc7db10891fc62f586328e97462c0428087075a0cfc8c6469f890e161a315c7531089189e3ea85990b0b1fe42e5457d85ce12ea2bdc7550345129629087eb0fae14e2195c30f07ed07ce2798647094906062f785ed0061020604088f503021fc43cb87ed0ef207cc32481fb835a221a0f9c083010e189c0d6c085010e0f0c1e39186810306b434f88e503e616b42d781810fda1de442d80810106021c0fd88cf0a121a6c18d832b09460b4c44344a38652437a195c85b0102183481988eb0612193406f832b110d07ee0f986d30e020f3c34f88e50b5a16bc0c087ed0fe21e5c3bc885b010202140418087075622ac1f4917d01be1a6c195831b110e193c16941f3a33606b633288f103021fb440b87f10f2e021404480870ca245ec31586430d62221c1d683c3115506060428089030214740d6857d11b906b60d6869f11ca15ec0c086b90dfe1994335866d0e06216c04080890106021c29581f30b16123c28485e103a207f406f41f38a5a1ae437f866b0cda1c0c2c281d703e6037c0c5850f077a17848ba8dce8303021404481fb11aa45e446e84a310ce06b434f88e50af6216c04085890302466c0f9c66d0cd6037c0f9850f0bc1128e0fd88d5035a1a7c472808901061d2c27485091186233c21284a30f8b1f143eb90208ea319b406f474b8d3e23942bd85e103c246441e7869f11ca15ec3a888dd0b120214041808703420ecc3a588ab0f1e0eaa0fdc69f11ca15ec0fd8c878ad217720fdc1ad0d3e23942bd86d30dfe19ac336870310b6020428780df03ae16243a888dc83e707ec0f980de9033020c04383cb0c4f221c19182d28af7021404485910b5215ec46e41ad91ea1a7c47280890106021c3a888dd0b5206b446a86c7231e233c32388190b0e1ae435e87030dfe1944643862711e1321e1e786470d3e239431c83b111561b8c64a481991ea463c4678647035a2354363869f11ca16a440c86d30e061bfc1e78631190e32528c0c795112a219c3a9812f0345321e04280870dc6321a64ac0850112020c42286e90ea61f243cb84a5231213a443385e103c20682643d1811929206647a86470112020c04388f123361944313c62710321f24643518f8d3e23942d4918f23371b4c37f518f8d3e23942d4918f0b0e121c8ccc47f232f19dc8cac31723231b4c381518f8d3e23942d486b90e061bfc18b918f090e11fc33b518f8d3e23942d486b90e061bfc18b86510a3a23d48c781ad11aa216c0408089010e162c8c888f10cee189c26c88150bba1f5c2af85372327108425951918d721c0c0eb86ff062e19bc06f83b30a1645740fd85e0a31f1a7c47285a90c9218f444388f1090e162c2c383cb0786457435c81d70e0506b636981aca3030ecc4554c87894a13c446141ad8d3e23942d485250b12161c47a80850106021c38186ff079e075c18b84df0cee121c3168631119e1b0c32383bb024a22ac0c586e3075606b43cb8c870dd11d4604280890a4615f234fc69f0da60214043875110ce463c455918111d618fc32288f111ea199438083cf07561e543a99182a303463c455875110ce02140439181110e0f1c44a833f23060eb43c7874aa3031a7c36980850112021c32786430c92233c47888f50bd6) (ReplayFast.packedGroup 6 0x499e1b587eca4cb1f5429b52638a5e1b0a930c2751e0906ae069801f03560ecc0c541ef833a07ba68fc6bd0a91347668e8d2108b2347a92fc0d5018a0b6c19a525d88b2341292dc37b106d0276166809ca4b30a847e8525783da174a92ac2072011422617c9088a29b09d48a648d18eca0952390c03f0e41232e1389248916322c4465842711a10e5e36b83969ddb3bb42308eee9d3b17a431f85fc909f133c1808085007e213a6e2c7b70ec536d617f90d89a17342c74e819b1b89342e0ce81971b6933d635986a70ab133ce39d814c99cb121c3194ce399c633d4670819919e5338e6718ce50336342a671c19d032e338a8efc2250c9a180a438c8e310e223048ef861324a713d4479524b86ba17fa8efc87922d60e7444e888f112545ae1cd88788f4b004400287a49c5f11842338e2ea26719148fe4f538a3e14da447c6d5111d3d462a88e569e67101c8b54efb9df609fc79548e984e209d46aa487190e201a4032806311d23ccc6c18d090aa235da799c8711e661b6a7a3cf530aa2399a799c87111d2035c06286d51e6621e4309851924962272799c0d7018a019c13d82831ea244cc79948e981ae034c36d86d30b7921c636c887101ae0354069806700ca15b42de88e9113a0e341c9834f07ed3a068ef807291d3035c062806700ca008c00a924b0a32183446088d311d2110c2148f4706ea3a02925c06700ca492a43dc87b0fed49463c19077a0ee215a1cbc06700ca0f9c1a78396a4630f041f8488f80ce01941a3839290e3157c2b680d7018a21c428c86130d3218344479230a49f092c1e38248a463008c00a844300ce018c46088d311d221e42148d3905063ca2447c023002a110c03188c111a623a443c842904ee09ec6a648718da6019c0329251113a0e4c1a38871111e184c30888c111c6234c47988e9231a1612447c87901aa03140318015004209cc13d8d2d246218341254871a49e494c438839d111d494e03380631a7e01a47a48023002a4952928c06900ce018c011801524a23d2469f924f24a6495622e8f450886182477e82812499494e1cd8870a49f019c0318d3f00d23d2401180150c22110c9278f44a4a301a40328063004600541ba8d051d0609ec92684431cfa493e22e88c0a49b184443c524b9ea20dd4746520181ae03149004007800e01ba924c2f320111c263848254a48f1af4360821aa48b0b041e182baa487080c920c30104a9441688287cea47f405c22b523d881e123291dc6d70e0148e62c08192a46f413c13247bd88ee19743fa87bca46b0f1405452338ae605fa918c26f04ee0cdc6a9522f80ba072439941a981f206a4054522d838e043c8b2522b883a1b0a914c0c50186103c02a80309feb160c7fa425b85f2096a913c0550881489605384b6a447137c316841d091d1fbe41a88170c451e563ca87ef0af138668b884b69be3385c70c85511be148860338267004e037a90fc42920cb17a42fd46a583a223d219cc63d0b2a0ce435786a50c46419437743398b2a18f419c9212a31b19142b38429231914ce35785330c01487641386908eef17ac39c87770c65486e24384b8a43317ac1558634a42f193c04b9215906a1f1c25452138b2a15da876c01921d948463268221063e0b5a907c5f70c2920a64048828a41b15b436d4f358c3e3cd277cc3731df147c636591f0a4171b1c1a083dd238d48267a283751cf9481e2788688a40b0244046858a9e7f39e41ba8f3ea407034406192018d2614628ffc4f320f547be048808b0052005c8f780d101860244045860d23b947f647d85cca3f702440478739011600a400b91eea3f30f7444351f78fb614da8fac4410a9147ce32886f0a3e30f3c38051ef888612e28f6ce05033236322bdc57b0dd13826048808b0a1212da6dec2a11b7937ee048808d0b52162a6dec08f1bf636f40cc819b1c1136f66fd808b011e36440cb8dbca3d7148429c51e7812202348f351e98f0e1f728f3c5250b19479601a806ca3c7164438151e1906a1c4c344482b905620d274ac835101617ea6fdc08b011e02346d78e95033a37ea452c3d107ae2292426c84d0de123f6389868c91170244047913e9113222c47e86491111222e31e86431115471e37191c69b6337046d851d19c56066c6ed4dc1a3a238340cd8dc09b6336c474c51df8f1a1c7239bc0e30e6e01b28eec519096d476e2ca8578a3b33abc77381991bb536de045808d02b205740da4853833a065c6db481f903e214a8ebc091011612da8eac85b0a6d474e332869a9bfb201c40d86a90bf936c66fe819d1b6147460cb81991b29473e01280cd02a54736186821104cd472e835814ca3930c1c104828504cd281e50a8a07084e27da8e3c6430542444a10bc21704321b0a8e2c08705e21cca8e1c2090512099a8e0d1a9079602aa8dfc5bd018e145a8dec5d70b7946ee04484c9100146e613a8203044d46de0eb83bd031546d608291b383a2037a8d8c105235f074c06f51ad89c6113a8d2c69909aa14528d1c30505b2468610582b8919b17a430048bd80ae449a458c8bd116210a446648bd8856109445e5183893612646cb5181a14e15e23bac10701f23672393c79b0ee9026e3a38727013542be18483f0813342dc04c48fb8ffe211247ac08f061e037a475c10f02263622472c2c7040e42ba46ac0570061233e06580c90dfa))) (q (q (ReplayFast.packedGroup 6 0x13c058457b95da0cf63648a8b26d230ba107c3c5041e267c1e1936107860f14107857b0dbe11c44b9833d132d15ee9a586c712422494948934e867b10ac32086c7108a20c431487c91012129c16488cc841f0f0c9b083c3067a15ec9ad812f0d8e11c49b3820f012e1e1463886dd108a1f249a184a68f0b1b1c112842b0f0a129c1af87c70d5a20d2107d35b182a083c1a786d52096123c915c41b24554d9e9ad86c715062a84557842b0dba2b8e42287db0a3e14ea2bdc6c708e24b1c5718a4d0c9e025c42287c9094e109456b433d87864d8419e83c326ce1b7c9ac936b012e15ec0b985890836123c825c0cb20954dae3638c1326d308949965367a6b22a0454f93638d8e4d8a9acc63f26b14d9631f936388564d3a19ec3c3067a4d869a9860f091d4d4e017801d26a5183e06e80cb25d6183c197534f8bd21b7c41888090eb90cf61e1934f0dbe0cf42f4934f0dbe1b1c418880915c24d7e215875c98430424197433d8d8e11c456f8a49012e21143e484a7084a2b4a107ca8318422d0c11286dd067a083a9aec4df01bd4d6e9ad864d0c962a0a9adcaa10c9e30529acc6430c8229fa825c0dd20964baa9abc6c7149a2c2c571864f08564d5604b88450f92129a9a9c41d081e182c3078244a6a3013c055534da69a0d7a9a7c6410c7e2b7a9a6c6b30a754d2e320863f12e14d263ed853ca68f10742fa52eb89a64baa9a2c52d031216229a1c42517dd4d06269848e8f0b1e143c387db0dd21aac29d533f87ce4cf636b8702a0831664820485b90b614f299dc51f11b94ce62158f52a66f16648fe53359f2a3e3422c8f86a66707b461453318ca21fba997c6cd1f954cb636f85e90c7e4cae80985fca6530c5c34d47ef8dbe17a431f87eea64f12ac26985450a4e149424a532589a61462991c4d30bb94c862ce8576a63f1b342ce8fcaa63b125426984baa637036c1fc50e9812215142a3840f21d14c662079316902b20544049064a62f15b42a25315825e3f32989c1d707ed4c463f48584a61f1b3c1ec86f083e307c406f530d883a1252985c3e70dae1c1a818c7db10190ce6573833915dd3f367e6903110314c260838518a60f10a45fe433986722bca252c567094a484a982c4f511f54c0e7f1921286732bc419c8ae8a603484c5ee52ff82120cda97ec645235527961ce839913c938ee1ce839913cd1a0e34386831c754bee3298bf6a5f3194c63052f78ca630e297ac6531625484e2909212a5e714dc2ac84590b9528061ce8a00a5e31b4c8a752ef80ae110a5a8c39916a14bb63f387f6a2e314248b852eb89be1a6a518c39d14614aae955816ea1df43bc20252e995de4b9e1ce8a18a5cb04bc40c52d18c7a4b42971c42920414a7694e8bfaa4df158409781ed24de2062970c55f0db52dd61cc8b74902f205c42a86f0a5bf10e496ec2410c154b6e1cc8b6ea5b30e7451452d7888612ea96ac1ed11f54b4e0f6819ea5a313d48d552cf8aca2f32966c211061a0b02706c12f03da382e70583fd1c194b2e0e681fe8c531b7c31f85e90c5115ee363812f0af54b261888678a58f1b7436f8b18962f2c5c585863d16192c5e322863f162d1ef626587bca2bf015c8af52c583ba054a3b7c1c30edd43ce13d90f283df03940f751efa3ce47ba878c27b21e146fe26b91be87c30bec1f0515585fe455287ac2f321e9233631f88cc813b00fc04e43398ca60ce2919c1c52465487e31f921ea37300e48dc51a5821246928dac309236946f60e991bca1830424860516d807a45b28b2c1c722c94616323918485470bec15148438996210a420c4c7108120f617e883ca51f015c9475287897e4a1a941c1d9250549ae0ec926aa4d30c54136523987b2208a86ac1df21a9470607e91c0a26b074c89a483980ba20e2395c1010e5520b6071882ca187076491c5025861e49a27ebc045218511560ec84549ebf18bc8124f5d861a3f5a6a4cf5f1eba11746a452c38922123c292840f0a914b062208544a57f13cc2e54185830a4a2a95ec34f071d4aee2b486daa5731b3437752b7904e1a2a95ac30704d54ace1358315060e1a6a0d9c0f903654ac61048268a55f19142fd47a58f4a095a956c6c10725416e142905aa55744ac0b852a989be0c4431886768e131e9438452a7840609cc12945bb89ca077c37e85ba84b7081c12d52a580a6051a466c42b11994a8e95192a50c8e191460a52a5a54631bc3258c1ea54718f4320863f182d4a865468649187947468e88eaea53f2fe494ec65317e94a6e0808336a5332b4c5e6812f12c94a5e215842913e94a5660d842717e9026601a8098a473049c91c529384060bfc129516981ee45a2948c921124a10ac491528f85260b64304928d84160922945c5250b114a260ec8142a50f102424c8474a0470844811526185fe0dc4800409981c602640364efb9df609e4930528581d601b28abc3f722ae0fc2941c4dd0b0616ea940c5f1090a18ca48ed281250624741118924a507087c1108936a50324044898225120549fe01b80ed00d949f60ed83f88ceb082413646738ce6037433a527b8d6e1af4146904f24f30c1c133527780a202a293ac01d08ad1d7632585fa8e4b1c943ae8228a4e711646bf52718a4214da937c7d50ff2174a0f7c03d03dd232e10188ca91f723ec2e9526d8baa15c42db526b8b060632934c3b12009) (ReplayFast.packedGroup 6 0x2a0a3f5c7e30fd51d3e3a786490c8a2a823a7cc6f0c9a2ab2356c04d015115ee7d58fbb08ba35fa0c2c18515f5083e0f685cc830b083c29281850ad21d2c2ee8545264e24a419e4185841e14942c48173030a15ec30683c307664644356893b1606293458592c7163207b432686c5108a1d4c969812b231e157c99b46ad841e06142bd860d133e14942c483b323220f0c0b9874f0d5a28c432693308d5b1ab436486dd108a1d4c4b992d28d5b1b245578c71044a25cc35692d292e704ac2b6918e8e9f184c96c46ad8e9e1d5481586e90d5a0d7a494c4d312e6123a46fc9990c9a24a22bdc20f11be15a42ee84d3264e15ec2478525081e15122bbc5230aed237e46f8afb841e4dac24a841b2631237e10785250b12237c36992e691bf083c292931911be4dac24748df8786183446f863f0c862a7a46fc8df0c1a1b7c57d842116121b145acd01320c92bee5ac820e91bf083c36486df1062202440d88510a4a1624306934515f61adc36a88df0bd22d6421085fa96b3149498b48df87720edc1e193190122237c98b84ab086e00c430982472566086a57dc3b707661b0c9a38215262e1084309906518ae4af457d8b6516a30f643794afb946a0e6c5b548ef844a088c4db48df90e223bc2cc88de95ef0e645b14abb8d620d7a54ac04d01f602a2307c0dd2635129631f864312490cf62079226841f129419e8aef041e0f0c8258495083610744e98b50867b083c1e1860f152a0f0c252833c952b129457649d3869e1b54361497387864d4a49bc34f077d12961078af715f6129499f820f203611c49788973092a00bc016801d07860f14126814713a62aec5ac86e1126e04bc54a934a96b30e645ac4abb9896316498a899893a7274c55d4e1b8c9a206a70bc6bb077d25ce10789729c2b47dc4064afb95f6083c57b4afb894a4cfc23886d30dfe19448ea86c70fde0e645b24989878a051a252c20f094a25ce2bd83c315f512961078af7041e25cc2528471078638541e286dd0d8e26444c489291332484c3268fe29c2b0f144d34c53885610a45e149878ace10a429b4973894a083c1e1860f12e615ec57d497388e20f144b986df0d8e26344ce89871f9a24922bdc4d30af5313621488cc95ef0f0c3074a938a422332252c20f0786183c252457b8a121242252c1950af611c410783c30d8e2a4c0978af70dba412c24a8491005e00b400e840f049a051c6268509146212943268225107e38543f3842926022f9a626c6dd025e406c2388afb1462129454ac6c70c9a08944188e171c3640ac3eb835f0d66153429c44a5825e2a5454d84a514ed2bee825917109212bde3638c5318e22abc37082250c9a20c481587d7260e4d32549c6c708e22bec9638b19161629349ab864d107e1f9c909936d160515ee1e1820f0c1e2bdc1e1857b041e31349b68a92a2e31784825849526de45c2549c12f0d8e4c0c9b4847114ea2a642528a92a60711c46248c57094a2fb27e6c6432605313657b83c30af604bc1078fcd189a4db682593709f9b1b1c36f863f10622024996921f044a29ea626c471189a3f3462e536781f202a257bc20f26d915ee10783c30dbe1b1c2389367107e1f9c3078af70dbe15ea9b8c49522e214242f0936f803a06ca9b6c49126d70f0c8254af795ee2c3c2909320a6cf2dd4307d3530c1e12529abd2c726ad4d269a4880ca6cb088c4e050a9803642a2979c5990ddd1c1636a838e841f083c38292f3267e4d8e1cc8b4ea687061c1f585890d721c0a979caed0e0b183438252e787661c0a382c20f25ce11c4382933f07322db2382c7050ca24cfc36387ef073a0e6430989de8e0b1c1437f86b907661622973d1d51621274e309839b13a5475636384710da61bfc32887ef16112dd631f86431491083e306820f07862bb419e861325cd2b5e3649368947b1ffc3f287db0d9a147c2cc92f2841f183410748cd8d8e4752107c20f119a0f144cf48cd841e0f0c46683c512e724e449382250d8e4cb2466c3c5132d083e10783c3119a2b5c51e8973269608943269343025e1b1c5ba835f07321ab45af936190624d3e3eb881896eb1b1c3c386e90dba2dd29a5c39914b928f651e93438a1215bc2ee4a3d8d8e28c4998864d0daa184c1ce86db145228f42af81ed0dba4cda998c613073a26f2518c61314612b5e1e18ad7119945fe28485e095af2b5c36f86c70c7e20c440493690c260e7490f89b095af0e743098a2e919b1b1c96388cd149a2c2c32688310fae4b8c56b4b438a1217724a7c6c1077d23369638b090af718fc36388311012487c56a44a783da45fc1638404841f0f0c1079361094e4cfc4668b5108e230bc364857a919b0f0c1079361094e11c45778aeb0f0b1b142bd44a78786083c1e2933f094e1e1446689378732253a466d33f078a4d644cb9363073225123c2c6c7078a24bc49d9365126d129e107933f07862334253935b025e11c44b98b430732297404b878496870e645a1497387322d9a253c3c3041e233499f847126b21b7c36388450f9215ec4908973012e129c212929187322cca4b9c39914b124861cc8b3e919b2c4423893590d8e23349b18b08919b2b7c2bdc6d326621bfa107c3c5041e25fc1e193610786083c2bd8a8d180e025c61f8aef08e230c432786dd0d9221143e484a7084e2f422bdc3c326c2083c1e1857a8c53)) (q (ReplayFast.packedGroup 6 0x8643194879823e49aa436c1030baa4e822cdc6312591165e7548e410aae3aaa27bcedf1db2155c72543978bd618d2011c6650c69005644b889310e21644803856d2336234c1cb84f7073a21c447185932402035c06a8023002a493422185970c2619dc45892532835165e1cc886c89ef0e6444d43979182225c1cb9411112621c4803856d0b22466c4698703073a21e443888e30b2e164c2cd9201079e035c06a80d300d201940318023002a184c30886770886185c4588d012042506c2ab87d309ea13dca02878f115e42cc88a48b1885222c441288d8a83701a403280631a02155c7d054198ada401aa0bc645189b147c62651e3879e478a451c34f0725225e032941111c6019c4388599112e0e644518393069e4e4aa0ac0e3282700d4849541190e2238c2cc86d30daa225c1cc88a2a81f133c101903ca81b11c4319502782ea409aa05c33f07513ce61b98f389ccf0dcc1b88e66a813019c03294078d7e1adc1c9540580d2018c0338d3b01ae031401180150c2614643088f490886119c7a154038faa3d4aa00c311042e49121f0c1c307c143d61ba90f4814f029c25c46238c7e188a832c63f20c90276073809ca2db03948b64ba38dba2e8a5ddc6dd17754ffe36a8fd88aeb1b842ba51338d8a44ca83cc05d20f140f681e9240a7fb119c01d806ea08701248214e1b8d8a386a6fec6c51bf9465636991950dfd4fee3ea92e6a7f3015421f53f78da63f629fac10721414fce2b58546a7e30c8c20247518cd61d422f0c5a90bc14fbe2ca8822a7db036406d8678a7d7022c04884b8a7d30234048858ca40b03342de9204a7cf053c1c940ad81ee02b276ecedd1ed6100c77353e58e861c5a9f1c1df07ed4f86133838ca7bf07440da53dd8b3241ea9edc13b03f215ac2ef81b52186151a9e8c669279e1a6a9e1c43509752eee37186df17752e8e37086e317453d569e88f869e07193c27788fa9ba302449e14dc99b923d546ea82c91e1137266e482c5059a37426e4cdc9058e3c0a529c3d907ae294a9ecc3d707514f5e2c593d589ae16f29e9c0c3019e0cba9e8cfad0dda3eba9e3c0dd278d4f3e182830b0c694f3618282b8a64f031c99350b981b242e29e5d3af27930c2419753c781960cba9e2c20b057d0b4615082d0a787103c01853c181ba0ae29dfc61f05494ef620d848ca707031c9c153bb8626099a8fbd1f70b194ee618b867c9eef354c7b9845d1eed4ede9d586c2963b0f5c58e53b593ce0f444f949d787b2275a9d9d2c502d14ec67b58f0f058a3d629d7c0c9018e0fda42dc6c710b54eb631c866905714eae1a5834d00614e8e1a893a2a727019c06a9392a7534e9434d53a783ba05ba9d2c0c9019619f29d1c35300614e8626b8512a73f0c54133539d89de174a9ccc59927314d162b09344a7371b041c74edd87fa0ffc76e53998b3a3092611cc2307fa100c7744c239eda0ffc76f411d89de308a08dc11b023a1b0a0fbc1d30b7907c60fb81f0a72f07441fb4e3b9c7627529cac2070edd32ee65d91aaa727019406983f707194e462ce851aa71f14ac247538d88522d6273ec5212639340673e8d0108c239ea9c5c0c9018e0fe29c4c1f90bc94e1e20684528c4717a4311538586120fe26f0cde11e294c7698e883e901f203c16b51818d9a167429191810ddd4e0e06585bea7030fa43368700a6ff142c28180dea6fb10bc2a4532d805e0922852d0a50ab915e63598578a5b3164496c4811845a08e401846258c9a1b1440d883f265a209c408868b058a189240ac8150c494dee326863f151948460499210a6cb08949b24bc5885610a45e247eb8a461fac2bc50c9a19220129bcc6cd0a4616748c08782a6ef46449b585b6a5f34be463147cb8f961e0a9b8d20d0d724dc29b2d36514a14dd627988fa8e9f1d3c31e86430c7e2a8a43dc87b0b994dce32986f4a6e304ec9b7c56d0a8d205e40b86258bd218925acc6df16b1203e3bd880ea6db20a4348536ba06613948c853698b6211fc2c547eb8fd615728c4c02f0a5d12868c484a0a6b70e645975359a6b24d6a9abc41908ad4d4e362932ca4e310ac938934da062180a9a5c4f109414d162b28acca663032c2de479f8e261e7a993c0db0a254c8632885912335414e98c85ca95df11c48294ae788e2464a56ec3ff1f950ce656e8ae715de11cc19c482b864620aa98ec7e70af14c6e2b3862720412bee2798afaa6331ffc417531589e613bc5e953078b220f3c8c853038ca64c3a980c3230d154bc626e848ea5cf109481052d98ca21bfa963c6bb0e014af63e387d8a57314842bc52a1803600bc21f51db8a42476a909d2a10c7a190c54751f789ba16f28efc323235547760458091018603448ee51d58a3e23328c7c02104360ac406f51718a1a12da841c4f309ea2b2a825c4dd09be466a57ec5990b262bf2820c0cb0b6d17162e28f970b923ba22e2c5c50b863b92815cee71f2a171c7cd501b86aa0d5c0184fe38bde086a7e6c2ff229931e627a8fd298974c7425c4c1f860a0aea58cc0dd0b6d2c2e1f383909563103c2474a319462190c31e8ab0925324a432086430c7a2a12581c05d21052bee2778a78955f167495c4aad858a1a2a550c52326412a4e3708a92949b15848204a3198f219245574973a3be20a47e9493b844a4052494c929183e193c5564493881e124a494c6470c92) (q (ReplayFast.packedGroup 6 0x9fc01c80710e3a1dfca618da309ca531e6d085570a9a361ca62c15d1b3d530e6c9827f01ea0bdc3da8685239a0c9c1628d90a983054c6c354bf819600bc22b54bd81fe0404a5dd48f1b1552e6104828704cd1cf6266873d1b4152de1d083faa96b363ca459438a95752aca59c15b1b0d52ae2a894aaa96303bc03854af85ea3652a56c46108be3384a55c1671b3d42a614590a900fd1c9e17e82a50e4e1972a2bc4dd28ad52a60a88390a94f10546cc54a5881251fc6cb548da4aa3644047948d19c2100c6c98309020252946c48085200240241ba82031b0e36348a4829105b24f1aa52c101061249546c88063011a075c06f83bd0fda4c4c1b586d7200202246cd84dd229e0a5c19b5255810e4952a46c05f294a517c043808506d636443f68d88841b015c0db81bf037a06ec0dc8da11b2a361c6c484d70baa0194046811f0b7a16dc44a86fb0b020e04106948ca94b20048048715000a4a12a51c087011236446cd84d311e9517e12c900120e20004a2f54a184e209e46c68ce1293f52748808d9ca93b526c6708ffb01fe521aa4dc0f5060209e4a4cc46128811cf626384c11b363674048873ca92f0dac1fc5495a1ea361aa49c31721b30ff46ca4879a1b2361a0c9cd890b0621e408f83c503251ed66c982f701ea09bc23094411b1e1a1426082891b1a00e403887150e3a1ed43bf832705860b146c890230c2e1972302c1730c0a33840af815b1b3e362c22d94919b2e44eca47c4031b2518160ed846308ba11846cf8d971b3a135c2ea92c50b7a16dc00c802d0242048c37d86c30c0a1104255858ca91b4264018548b9ffa52261398d8ca90f100c6c5548587620f2c80e5147898a03bc1418685228e01d23a8c0df0ea2453c26b869a9ad752146b584611f51521622c845d1af92e7e36f8b9ea90702a425d5105943a0f5c4f54bb7976e0f445b84e3996d60f445d94b2587b20f5c5914a6187b20f5c5924a5394a629841e88a68973f1b843718b9e893f127c71c849d1b39127e24f84991b35433607791052199172626085c908be1402087c10f20f1520602a8146a19b1264866515584064552a2cd45913ed51fe025807e9e7f13444244e679cce3cfaa3ec1f50bbd51ee1eb83d9164151e6092818a963b0f6458e547796aa0f445cd54758c961b1440d54738c9629aa997c56f0b69481600d802f0885373e06680c303fd23fe36e86df11fd22b637186df115936f627985d290d7349435e93e890bb022c04681b510ba21ac6de92049b5f0a84048808b011e023404b8dcf1b5e11cc0ba88aca40b21fca358876a3db10d49f54e9781a24812748c3c7065d38161eb932e8fdf1b143f74e0181c600d4036913d0e3537de33d86369b7f36fc0cd8e969b7747b46fb4db99b723a440cd8e049a17066c6dd4ce79a163802166c2cd28e6339c1628ceaa8e70b1c1648d269a8b030c8a04d33811e02341f389369a4b0244047863899d334cc30f8d448a87150c22142cd99d234941668d46a8e30c8c6a74d1f886a347c64a546f805a14aca36c58d0e52161aa35c08f01221ce296ec43b25b951a607d80aaa8cf17bc1188c94a16f157c80342dd85ba4172416d0b7105951962c8869e95ff160c8054a25840609d412b49cd939a2bfc1108a4691df23bc54b821f1449518e25680fd09a61452a30cbcb025e258aa2fc71500d95176136829896b318fc5ac545b83be177aa2cc9c7025e2422a2bc41b0afe125208dc11b006151562c692890b0d3c5e69684631e2d444600d9110a8a70134058545189e21a42a27c4350a894db6322828105064db4301544d936a0c94547544b81de03ac76d50a58d9a42943c154498a3e1b3437985990ac24292864c56b0a9502b602280ac8ebb14842f4842b0eba11cc864544780aa1512a22c3dd06820e9a6d6c19d032e36b29cdc6b92735510e1898264a883133c3844b7d85422de42398b7ca87f19cc33b84e50e0550f618882c0a87713542274e9b8bba041c2ef4dc38d8e206a6d9cdb30336065c6e14db39b66067474d4e019c0236626fccdf91b1d381e6ff81991c1d380670881991c0137e66fc81991c0d50e66cb8d8f1b32133c101840708b640f2a1bc02d02a528fe51f8ab7043e296251fc223044228fa392c61f118900fe01f82cd0e4a0272a13c039284d50d601c806ea86700a42205431842e0ae20c6c571031950be2098440a85b085c80e542ba0fa4592a14c1bd1c85509e13f806ca84b042428a54238c9219145395421818e036c28a541f8246054aa0ec18b28370064a0d516d86820ea2394c1d903150a9e10282c9054e1ca48b6541b805a110272bc3711cad3ce61ba8f38a057040c28c8fd70a22134c25c45c58b8a40aaa08c211061a0992a02c307066d00368bb844d001a004480453a18616435c7fb5323a4f6472430552c9881e4bc295ec4d10cc5494e2d48588a49b0c5413552018b4e4c8c2c351538b261732866c4bf09fd3aae02b824c883b1af42c4858d083a4bc240fc81f0f053aa626e848c905313c4213868910521d72720c4bb0a32120425c4e3b8916161a506c0571ba120862b08821257a3d4a471c6471419236671d839d07362af2021c1cd0315004e20480430025234e02d90cc9183413c13448b184120992457c37522a51cf6081806303be1cf244dc08f061a037a44bc111037205f210cc2bd0572) (ReplayFast.packedGroup 6 0x7c60f881cf1b16076ca7741f1a956031c00d807f1b0e07c482d8d8683e303641338d8b03a236540e688eb1b12227c06d80d901a603346418c850402084c10482111b1a36441df83a303e2241c0d287550dd20b2c151942b0ee1416e82d8da329560084a77505b99c203ac0db8f3f2a5652cc0008003007241e46c682f705fa53bc6c9905b1b2152ce44f952b01d606dca59806d0012472aa59c05b113e06dc075952b212641d46c4830303ae365244fd4b304de031c06c889ea967036467091c32965537e2ab8d98a95703641334f3f899e132ca6f40b384de02cc0e88f3f1b1502ce6ca94ab01650a16a908d8a816736541378ce1050a000400480b300da547638a873b22c90a166708d95060653bc6c581cd03a636246d084d12a3a00e46c682852a3e03b46c9551d83a63684268830304de01740db907501da52f279fc1d71b120214a888ce12a5a547479f9522aa3b077c6d084d103ae362447581b701b6036467080eb2a5a155ca8e8d98aa5b0bdca5e552b86d603641355529810a41e2a93d0731b1110062008d94aa4b0b64199552384123632a90c4011b25547e0898085036e0dcc83c505ba0b60f948d1551d810a155401d951b8b72365a79fc1d103be362c79f8da0a9db01fc6704021842236441048d8d005e009c010914b1b32155c2a88da11b3e139480786fd03be21248de94ed021554660ed8152aa2b22ac6c5838529dd52ce1408d8c8f4709bc274828f051a0a246708d931b1a00e4a598d9908c21304a5887150eda1cec3d195152376521aa8acd93062a19dc30b88c31b223f3c954836b1b36102c23d85712a2a361ca8bc38521b1545603385510aae41cc6cf8da11b12076444d85b70bae042aa59c03909d2138c2dc94b31b2e185c23394b10e2a1db43d188c31b224aa46cd849f097e102423b54bd851a364aa59c31509c619da12bd4b31b2a130412b8d8f062652f4147889ea91b22aca434257840622ac6c580f30376018c12b876720320534a4684030aae23ac1808d931b4202346d18101201d544e14b90c6aa230a2ca47550fa9663654137827304fa363c6c983130202227aa86c01b04cd542e2ab8da0aa130dcc101827305fe094ca7dc7670eca406484894f780120532a59c8ab29a93fbe1b98d8693b327647f754ab851652ca455c8ab295542ee18590ba915703fc4558d8f051e53cc4ecc01d00fd22ae4558d9529f622ac6ca825101fe059ca3f807f1b3e365c0ad801d29ee361c1c6837b13b211947f58d9ca45f4a9c6c648ab915648baa7dc29729670ff46c9522fa45e52aea558d98a45f018c07f86a51b223fec6c6922f052e364c17c820304de09440e894b304a61d8c84a88c32a12368c30f94dca45f018c07f81d11ff63634128816728fe01fc6cf8017003a037c13983171b46115ca1c48aba45e363c14788aaa45f136c6cd84d51b3a138425e806301fe0744a848da3245e364c395913b052e53dca7d522f860203fc7fd8d9b011236846ce827701ea3634101825102b652cc6c3825320ce48baa84c3172296138c01480dea967363c1ba94b2aa0f10046c55505874605faa5fc1bb037a50d66c383851b29436e10282f904ea0952834d06900e121260848d9d29c203840808ce1020a362ca828d8f010e032c06490db1b3252fc133826d04de212417d8d9506ff0dfc1c39356a1b704146c5810119c206ec043805b0212367407080cb018e11842ab94351b421c5438f871910021f44a6d82fd1b2a368c88d86fd0cfe436c2de550583760be487855038aae5302a80c1c9037e361c6c5815b23763382a7fd0f11b1d53f630b82c0a9f7059c6cb84b52306367ca7cc46513e95226137810322525222a7bc049291153d61378ffb00fe363400e94f304e6363aa79c8ab08ad53c6031810101bd53be1ff8d94a9d711842318d9d0baa367a943c1091b3a04146c580e10196031c6cb918327fa119c38a871f0f461f4494384fd0ae217042e385b71b41539e6c9828303c201ac085817101c24a14a138033000a363410686092492363c1048289249d536e04382fb2121488e0a8806506d612f4a748ce12446367ca7394eb1b32131c26794db1b36368c6c78091062a037aa75c4bd089d488ea7294e919c212f40a8806528763664a7584cd098e133c6d08d9b1b461754a7780910b7a16dc6c786d70afe0e0c18a86c301be488c316850d287d53be274815106d653ac6ca94d500ca05743ba94db1b3d438e17982f91b26438c6c854ed89b21bf42ea85bca9d7054403284bd098e13342678d9b1b42368c04886fd201e16f42ea94e6a9d3056ca708d9d29aa36541c0838929d23664267873d062e368aa74c4191fd5539ea71817102065396a708d9ca9c71dd4a70c4c1097e537e6cc94dd882a366aa6dc0b9017e12f423184c7099e366c6d1809101be0c441858d911b26081c13c94d984a641a403a54d587fe362a46ad09911a95246a4894d4a9af06ec0af8d86a9ab523c2748471227612d48c18101052e3fec03f89f51b1a006c13992791b1d532e2ab854d2995534e17782f105e636446c7821129a30a3c13354cfa95a362ca48c45929215336a559486a997361ca64c15f1b3d46eea5680611b2603d413f803900e21c5483894c91b1e0bcc101949b04a6368c1b584e509be36846cd91bb039207146c388951b115326a568d9301ea))))) (q (q (q (ReplayFast.packedGroup 6 0x20749ca83791b36450c92290111b2215c4a824379805a16949ca914b1b32196c08f8d89010a0cb40e192cd1b1e017c0908123004a007c01080df103a1cd43df87330ee60a143cc8747021a00ac641840b1e7e491433e8d910dd61bdc10383a307c20a8c361876f02fe0df41bc85e70c8615d279fc05f0042185c23d857129961b0c3178f3ea9971bdc2df53958b4a196c08f8d89010a0cb40e192cd1b1e017c01681210246009400f802101be207439a87bf050a1d1c086802b1b424e546cd857324660e8c6c89245297b185c23d840b0f754e566c49143257b162424a514380be185c3188f3fa72a364240ecf3f103a368279fc021229636642608d9d1e7e131c6cd4f3f9e7e143428792f10cca16f2142c5a50cb6047c6c481c3259a363c02f8085065a0304a70802d0b4a047c6c481c3010a0cb49668d8f00be196c0608025003e008425e80df103a36846ce877512820a1279fc6770cf618b4593c6f70d85207626687bba296366232dc01f004a008407080b301be13646ce45a5823e36240e1832d021a007c012802b0042368c32d80e10166037c6ce84d509ae134c6cc8da11b361bb42b9854d1b3e169440e87bb257a21043f9c617248a36422d2c0b31b3a135c6d084d31b3615cc05c87470fe605f42d281eb02ba362a32dcda3023e3624042832d03864b346c7805f1e7e1ccc3fa9067164e196c6d0511d88a6366232dc6ed259a363c196802b257a185c9228d9104b60dac32d4b27a59a363c02f811f1b12021419681c31e7e1ccc833802d223a36641b89261254e528413d8d8d1b263ff4670465b823e36249668d8f02420cb401592451b220dc432d4767898a133c8a18d9c8cb7070c1e7805f010a0a6c1d1825b077e2c9c3b387650f32424432d83e0a59b053c966542b851e3384a00c28d0f694b36015826ca18311ec849c3a129f9416e1448d8c865b0bbc01594cb04da0d4c1b590c11b460cb4a6580b705de00ac133826f051a364c17882f51b2236543178385070e1b0c6c381271b12416c849803923863632860d4cb05de00ac17b8d9307170a34133432da9960cb46d182fd1b224b3418194bc865b0cb427184e51b323684860802b29960bbc136812307160e146ca9401285552be23094cf19c10cb6a6582ef003e0094015802101be52bc1608d9105e2364c33b832d04cd52be01282ef003e008406f94cb005609b433b82670cfa0cb41f394af1b25408e1e19023077d532e6c782ff05f236546c883b11b1e008417782ff1b2a0be46c883011b4600b401582c107e20cac1a986fd29123684091914b29be361aa5ec3b11b29522637c862f0d8550e60178452a8570bec6c853bf87fe04146c5510f80be02cc13d837120c21d94a6d81bd038e362c6c3815d221e367a0f8c30503e1127e05984e91b36127c25f84fca45f138c010830b29e2005c39545c99b321724a658da08b93363c6cc820324821d9c80c8765099e0c0402f88ab1b1607546ce80b30b92367c0af94d71b0e42441ba94f68b9302cc6c78d99040649043b587d11156362ca1c85c90d0a44ec6c951439fd63662850c30b214142d6075806e800f001c39fc1c9037e361c6c5815d0e7d001e04382fd099e018405987350f5a200438a8461000e20ca475c2fd277d075626b810303aa367c2ea85190d3252aa0eac10309ae07546cc8063004244046c6948d1b260a5c89d8d451b2e037c86e840708b60c2c6c78da32912503a0ead11d003a1caca5541b7a296368a059c0ef01e602ca010c0211b32036c22740218042363c0db8d8703b6365417f81d51b3a073c6c580f311d6338423084c11fdf09ec38448eb836e361c0af81b71b0e07746d0873f8a9a367a0dbc1d51b3a13040108d8f036e1cfc6c580f30aae36840ef81d91b2a362447582ff06f654a239fc1d32a150a2ea468ce083ab0a2c67088ab1b1600846c7873f1b260bcc07881d48e7f0364a8941d58042363c85a8da12526450c04280091b1207540eb8d871b2a3fbc1bd873ea16b42d40ee8d86a16b07646c481df1b2a00846c7837b216a1cfe39f922ea5271334a158d98a45f00846c7828b19c244049175143851633848808d8d0042363c02f81b701821ccc80c90672526450c6c352938042363c0ed8d9506e24a9a8a1c28b19c244046c680211b1e017c0db8fef11d6075ca848d949fdf00846c781b722850a2e0108d8f1fde36540ed81d71b0e3624145901922310a2e7f78d9503be36840eb81d11b1603ac9498d992856362404280211b1e017c0db871b218a363414580c0a8571324a6e428b8042363c06c82f905e60a2a949cfef29de3652860c5571b0d3fbe7f78d87039e53527f7c0211b1e0dec17f81b71fde50ac6c580eb21e13fbe0108d8f0e82419c13d80211b1e0dec0db80d91b6a4a4c83080ed1b1a0a2e6c88d9303e30b64860402183e252f439d95111b260a2c0108d951fde5352934c0db018e14627f7c1cf1fde50aa44fc0f101da02ce6c588ab19c1008644f81f103b6361c0598da3004249a2a88c40307fa362c0e88d94a9df076c0ef950b1b0d52f60f88715297a416e82d8ce0a97b07c414682891b263634a59c0ed284d227e0f8828903e2363444f94bca857073c0e694b2913f50ac670803906d6227c076806d0e2a1cec86c81db03ae52cea938d86a95722aca5d542b83e2416e45595111b15) (ReplayFast.packedGroup 6 0xf8605a8d99001a361c00f80250042038405980df1b3a135ca8543bd816a366426783a5801a361c04281c107130434196907886f30c241878d931b22227c13c9254854700346c3801f004a008415140b5805a02d422b42a3a25a04246ca90dd06f6363a148c67f0d0a446c6d14285807602cc86684ff1b36125c7fa4123877a364205ac0b506d600346c3802b01ba09b408fc3751b1d02d622884e11b4200346c384bd039213546ce80b3021a0cb426d8d9b011241e202fc071000a094a008c7490ee61d143b2820706f60a8c18f8252801b00b405a8da30f76003405a8da30616364c18a8d8f04ee0c5c6ca83111b2244e400680b51b460c546c7805f023e362418b8d95062236441d182070616364c44f801101ba0214196810d005a1d8c3b290950e864244154817f098e185c09140b5850a1d8c00680b51b260c1c6c783091b2a0c146c882911b320dc441e4291801a03742284285823e362400680b51b260c246ca83051b220e8c1838d8f040e004406e832d021a00b484a8743055205fc30b861f024715c424a8d9a816b003405a8d8f0626436205ac00d0192006405a826f04f253b2078c89f1196527c6c640b5805a1d9c02f889f0022003408f8d89010a0cb43999067016a3654008811f1b12021493040b5861e364410392408023003406e80c9023e3624196802d003e009405a81c50372070c6d08d8b1b2a403c45591b50626368c6708d931b1e09e422b8d992882118ca62400d805a00441bc83891b360a446d180f1004a007c010801101be03841428d95259a363c02f811f1b120214091832d021a00b426783e11b1606e40608733001a40043a387f51b424af41b586170cc6167437594b702fd0e261488da301e2009400f80210022037c07082851b2a4b346c7805f023e3624042832d021a00ac26583a50dd60e246cc83e11b1606e40608733001a49543a387f51b42364491990930cc50f8607088ab0eea52b4a208ce0874b0e946cc838980221142148c0f1004a007c010801101be03841428d95259a363c02f811f1b1202140918121065a00b41c483e10c2e10246cd8291103a1b0c31783f91b220dac10390610ec61d9484a87b721220aa40bb94bc8523008414282911b29102631682910d850f861c48011050a4ee46ca43a581e2009400f80210022037c07082851b2a4b346c7811f1b120cb408684c7074a368400681b91b1622ac3ba94ad0e123382006c085200200341b58604874b017c04281c5200203041b5874707f60e84919438981e2009400f80210022037c07082851b2a4b346c7805f023e3624042812302420cb4086802d00561be437e86c31b4207141c48d9b099215cc06087330e6a1d1c83387bf24660e84a5e82c11b22442483040f1802200b4078837988ae3662078c025004200449668d8f01e2368ca508d9329e211da078d2cd1b1e00441428d9501e236441bc867b0cfa1a5434986311b2636746cd827919c222aca488d8a86f30484091802b29121022078c02d023e04840918011004a007c01080df259a363c40e80e1050a365402f8d89010a0cb408682910d860de437e8da1038a030439a87470f7e03c46cd83898c5a4af21bcc67b0d2a09dc6c942918df20e241fc40f1990632142058573246611ec1d286210c36154a008c2851b2a4b346c7805f023e3624042832d004a032c25e80f1052200446cc83791b461d5c27284df1b3a36846cd81c5081642443d483e080230a4413792cd1b1e03c40088d91097a032c02f811f1b12021419684e109b6138c6d08d9b1b4607142b987350f7e210ca52847784f63382148d2cd1b1e03c40088d91097a0a146ca811f1b1200841488d9909c2136c2718da11b36368c0e2861f21650a461488d9d259a363c07880111b22081c25e811f1b12021419684771b4613946d081c5201111de10384bd023e362419692410ed649543d681c507c23684205837d89ba366a148c0f10022364425e92cd1b1e047c6c4832d09ae36840e2925481e34b346c7811f1b12048c059865b1b3a368c26a84d709a636646d0858f1b3615cc1bc80f119c203ac6c5815d1b3e118c5ed40f19b1202cc6ce84d31b36135c6d085731b4622ac6c580f11b2602cc6ce84d514420a442e48d8c86f352846c9827b29163382008c4bd259a363c08f8d89065a00440e281b91b42362c27084d7115636646ce8ce1295a3fba008c4bd01960a146ca92cd1b1e017c08f8d89010a0cb4060873321221cd43a390670fea1ea43df83791b460df426d84d31b3236741f08011248209bca508d9308ee185c836865c88ef00ac204c3b105810f8625e844d1066117ca648ce086fb047c6c48085065a12f49668d8f00be03043a387350f7e0de484887a9050a3654086802b1b360df416083a1246636842708d99081611340a7860486fb366c6d184bd010a0cb402f87350f7e42443d487330fea185c3f8837d0ae6368427084d71b323674205865d089a13c423b437d897a00b400c847b08f2102424b84411b2d0de625e810d0056138c27284df1b3236846cd85732466102c8604285a59a363c02f811f1b120214196810d0056070c2d2865b050a1d1c1bc84bd09c6139426f87351b3236846cd87bf0ae648cc20583a30fe611ea1bcc025003e008406f82850e8e169432d811f1b12070c9668d8f02460484086802d0056)) (q (ReplayFast.packedGroup 6 0x95ca8785c8851707546ce88ab1b160084917828b1b3252446cd41d58326361c0ea8da10712364c1bc94de8713007c6d181931b0e22ac6c5810303aa368426891011b1a06ec02e80630042227ca69838907160a3c6c78375254e54243b28d95294642421c5c10313b10e260c98d8703aa537c6d0437989aa49d4395428b89be0c2ca78419382be367c1bc8d99032615346d04193801a00840a983891b3a22ac1bc8d991b1652446cd8193291a364ca8a8d8f2276365c04880b329d21374145948b29e20bbc8bb41939b1600840df81b9032636821c4c379001a00840a9815f1b3e22ac6c5948f003e368c8808d8d22765454a5a437982be367c20a8379287636721bccd9b09d252346c98297227604046cb84b5230653d4a7c425782be361c12b94aa8517130422c90fa84af04047fe90a91b1a0daca87825680bf36646c7805f1b1a0de46d1949b0515017e1798061016612f4065800d004252746d184df09ca366c6d08089295e1cfc399880120ce1c54a81836b00be3fec670437985e60c6c26f8d9b09ca3684a578089016612f4a668ce1007246ec46981bf1b150cb618d8da309be366c2728da1295e102c0448061016612f410482111b1a36441789501211d0c360e481cb28690a8e151828d25690a8e8e48d8d007204146c581091b3a016c07094bf050201b41468719239a53846c894db109250d212dc00d004215446c3838502a506de13c889f0e3201d20c1c40d113e140434281b682ff361c0e38878824f17ac305407180720bdc44f944100e2363c38a80670eda008417b88c32882364444d8d8e81e30c54910401f803e13a40788775297503c66c9869309b203c4a4990070cf503c634984d90a32364c2ed948681835254670401f80421364084830b02fe363c34b86930182145428c85d50bb636846c581bf024e33840788d8700ca007c2b491fa82ff0a349104127a9e20a5c8a040f1804203ac87890e305f2497c6c840c189b21a4c8038ff6817f0a34a1c8266817352148db401f82124282008cce1017202f405f801f016a0084008830b128102d60068027002e00a40488d9b098e48fc6cc401f80ce53fa008cd8b1b2610046c58ce1097a008400886fd0b7a00848be911a80230c5418b8d8f24b63652006c021004a007c016800d1b0e02d46cc80111b12049409380c1097a133c26684c70982368c6d08d9b1b3a160c24a848d0c5a1b0c37b8ff12506362c9bf831506160c5c6c78d931b2a075492d8ce0818305fc6c780c11b4202d46cc800d1b0e00842a88d9f030602cc44f80f11b3a364c06e85d505460c2c18285b71b46364412d8dc506f1060e05a8d99001a361c2a88d9f02fe363c0608da100223624196801f004a0c340dd81c71b16365445583a519c2368c0c1916f1b3a52b413d94408307175c06480dd2016060c965430d801a361c0bf8d8f06ea020400683891b0d05fe0bf83071b260c4c6ca830d2a0d0de60088d89016a36642b885831082366a186c17f061a3644043832d060e364c44f800d1b0e01741898d95038e1cd43df83151b4603740608da10022362405a8d990aa2367c2eb83a32016366c2b8884082ff05fc670802b29a105fe05a8d99001a361c2a88d9f02fe03046d080f1065a0434015838b06f206ec0e38d8b1b2a0e946d1817f016a3664015940104cd0e9627286fd23790e8e26e8afe871702d46cc8461018236840088d89005a008404480011b3601bc26e8583091a1c7c2db84970fa2170427e4379a0f20dac136417f8182368407880111b1202d46cc800d1b0e0174196810d005a007c012802b004236748b784d71b16037c0dd810319c215446cf85d50b6e15c42c18d9b0112102c39685550f6e00ec01c84751b2e363424b915e81e3007c012802101c202cc06f84d71b3903060068d87016a537a008c0b51b3200346c3950b06f2365401283a31b26004400f80210716037c0788da30182363c00680b51b32361c37e817f09821cf43ba8ce11b16525c41b417f81e2368c1bc8d950dfa00941d18d930022007c010889f0716037c0068d870382021402e832d021a1cb43a183a506d60fec1d0817f0ae24e0a1d2c3a31b26227c1d243798746364c0608d8f001a361c1bd8378874703c46d180c11b1e00346c381c1065a0094010830b0cb60e2ca7890f119c10e2e0788da3001a361c05a8d9909ca542a1bcc011113e03046c783a5016a36640068d87003e009401084bd0982037c6ce81030eea338492d8d8a8023227c0788da30182363c0068d87038202d46cc832d021a00b401080dd062e0c446ca8d9106f60e8c00883a502fe133426385711b42366c24a86710b7d03c60608d8f001a361c0e08085016a366419684cf07160f846c9889f01e20ef4670837b06f236521f0c38b01ba02d46cc80c11b1e00346c381c1021a008418283091b2236541d1837b0aae154441e83bd1b42367c3b180b30e863674936817e87170f840068d870182363c1ba83bc818300ac060889f1b260c1c1c540c1881200346c380c1062636541b983a4818303046d1800d1b0e05cc05a8d9900560084136826706a650ac2ab81291b3a15446d0852d1b3e114626b85d50b6d0306042800d1b0e0704196805d0812030480c810d00560c54136836b0299102605a8d99003e009401084cf099a13046d18da11b3a0c549fa89412975) (q (ReplayFast.packedGroup 6 0x366400380711b1e0bcc0c98ce104f2227c02d8021010e081c8e290910ee61fd438c80c11b2e103420a914b08ae366c6d180dd0c3e1a14154865f07ae42cc6ca40c18076119ca5840bd803e50ec6cc40b58376362a059d1211b41017e00f8d9900be368c26594dc80bf02cc6d0800700e2363c179889f0326338413c805f02fe365400f8d9900d202d480740b3800e01c46c782f3113e064c670827900be05fc6ca801f1b3201a401084c309a213246ce8da31b360c5c83f405f801a008402f401f801a008400f80bd0166017e9118152803f0034010801f06d6530400f8071023d007e0388d8f00be36740c98ce1000e09e417982590ed61e6c060889f003e368c384845d1b2e118c6cf914d1b1a08346c5815d1b0e07246d084d71fba46f433f86eb0cc103060388d8f000e0bcc0c98ce104f2227c00680210166054c1b5945e817f007c6d140b3800e01c46c781930181017e224800700e2363c179819319c209e444f80212936017c23084c11b4602cc6c8808f0622037c0328d870356216405f41ab838e06ac6ca40b380e2363c0c98ce1000e09e417984c108c2526c6d1844900be081c0598d95062e07540d58d87229202340488d891b3607142058da10dfa4ee40db86170ee21ee4154817708f506ae18b8021038206ec6c48d8b011a06ac06f41d580e2363c04384c103263384230800705e609e444f80bf80b602fa059c0711b1e081c05940bf900202fa059c19319c2118400380711b1e0bcc13c889f29b201c41b88d8e80e301c41898d9507fa001a038c067000e064c67080210166367483f8d9b03aa3664141807083ab02cc6ce80670042135406f80291fd501c60598d9d00ce001c010847103aa368426b889b01be364400f8da30c3e07c400f8da309ae001c0c98ce10a3253ac038905b10e507c600f8d91113e19fc3be86371b1a0a2443f41d5800e003401085571b0e545ca8140bf8e2a01d2059c0b31b32001c18d819319c200848e18d8d007209fc1d1871d0efe530c05f8267065a488205fc0b31b32001c18d91c31b1a064c670827f00720e8c38e877f2986368c44f87a30cfe03c405f8d9081e30bc40ea40bf80ce001c18d819319c2008444d948f2376362a059c007113e064c670805b238644846c68da1007209fc26180b31b4650e417b826d061a10546cd808920e902ce01084e30589001e6c98007016602fc6c740b38326338413d80f11b3a364c00380690326338401080b31b1a0a2c6c890890ec641c484a8715059607c46cd809101be0c2c1848da31b2a131488741f1816636341458d911b2642243b1909520e21c5416581f101e2367400380690326338401084bf221e3654184887d01bd0b2e10381f11b26001c06e84db09c6366c6d190bf11d50a2e0f880f11b3a364c00380690326338401090e107c24a3c26d867f1b2e366c01d8467219902ce0788d9d1b26001c034819319c2008405941f181e236746c9800700d2064c670802104de0a4c1468d8d1b1e02ce059871520e2436c9218d911b46138c87040b38326338405990c481e3364c0038069032633840108c83190a13a400f869909aa46946d190e10a32364417e80f11b1e081c0f8826f052609546c687630ed641c401c90950f361c549428d8b1fba176c6d08d9f252601cc2348d970956366c30f88eb0cba0b2c8d541f18042001c26a80f11b1e01a48708d91040e1a6400f8da306620b0c0f88763212a23aca6e41f183260ef467040f1851a0c1c910400781e21a640038d8f051a5012003c0f10d32001c6cc819319c20a2c6cd82d91b2e11746cc800701e21a641458d9b05b2365c203801f1b460df40f842d989561452145cd9901e2007c6d184cf0d32001c0c98ce108160a2c0758d8b05b211343d381f1212a09bc19b8331060a0b0c6c8820711d507c6267903d281e081c6c681f11b210b660c98ce108c614642ed8d9e85170224078801f1b460c046cc84cf0d32001c0c98ce1001a00841be870908c614646cf94eb0bb636846c581bf20020daca8140f1800e36640c98ce100423674059846109820b646cd90d10f521f3c0788d91011e43746c7828b0cfe1a5427f8da323060c041c4928f04ea3632078c29b05b2366c6cc819319c23674230800700420fec6c7828d24f603c486e863b0e4a368a1fdc19319c243443d59067077b09ec84442d99b323674260819319c2118405980070042024486e8d8f077a0a2c1fd8d908517064c6708021060a438419a833700ca0b641378d871b1a0dd414543fb85f23fba1f0c3052a490ef60038021012243746c78d9d1b32064c67086951b460c0413d838983263384059949886fb064c23b40d78fea1982003cd9901ae4f1c16180d7097a03740c98ce12176431c19b8da31b3a19fc16d82e51b22363410280070e4e368430f837c81af037406b80d103263384010826f05260a346c68d8f00720e246d1924320e21c549428d8b074636744a094c687471184a584389832633840068021003e13946ce8da101661184a81836b05150de63af871c858b01a406f802908ad02fe18380be8517289401c906884af413c13341d5858a0c9a0c9c8ab1b16064c14b948e832752ac4558d8b1a8a07546ce80b30326361c0dd805d02020a2c6d184c51ffa01fc6c6801d02d6095c6cc94f31b1e0dd418094fb254d095e0ea8d9d0892) (ReplayFast.packedGroup 6 0xa8e02680aa85231064229428b8a5a14ac7f442858b2a21ea12dc4ef09424e7212cc02f05720afc188928082fb121c89f40e58be601ba04dc09b01ca346413a8eca81cb09fc1388d1681373b1c68a82791d89010602080e50332026c0be4255805600641244251901e17f2106c4f30d11081e332870083e319a433341d5886e15220dfc347036f04f41b441ab80a601240b6419387820fda0c1c3c1275d05fe19193f10f3e1a2a0a6c09100ce0c549ae412389a612b4248411f812213748d740f18b323112060cc470b32315205fc02d091902f635c86c1072102ee6b584671ae902e63f8942f0c6502d6327935481670a84a22407583be16f2038c2af0c7101be243863880d302a406480fd104a0aea02fc4b9004303f4054401f8d8e39f2008c6bf0d6e0e3a006c3172365002e0eb93de801312b48d4801d2681001e0288dd0800b19cc33d84df0c7100060c980050002001c0608d9302160bdc05f40058002001c0828d9305ea365417b8da305e6363c0058d87000a366412d85571b3e0e946d0400580020bd46ca82f11b220bcc6c7800701960dfc7e74001800e0004a71800103260034003810b000a366c00494a6800b002c6c3819309961324002400d8002001c08494e48013002c6c380070326130426784cd1b3a1dd4002cda300223682000c19319c200146c7800104de0a0c1408d931b1a082493c4003819209aa000c00b1b0e000c05a800300de1c743bf87150eda002c6c381c91b4207046c48001000a363c02f801f1b26001c0068775001236640348d8d00e200846c84071800e038446180f10c2e19fc34288cf1b4501a600387750016361c064819319c208242a88d9f04ce1ed41d28da28013002c6c381c90165000e00080051b1e017c0058d87000e03840c98ce100b641d4001803920f236341b5800880bf003404380851b223624010c2110171001602f8d9306fa00040058d87000e03240c98ce1004201a400281c1039206ec6c48da11b161dd403787150e3e41c43e880711b32526c6d190d50dfa0dac1fb9061024501c6003800b1b0e06ec6c58775039236840e08d8906fa0004065819319c201c42dc8d9705220a12038c0070016361c0dd8d8b0eea07246d0819319c2119c8928d9680df001c0058d870376362c3ba81c91b4203840c98ce127fa01d46cb94ad224a3662002c37d000e03840c98ce100b6424483a8765000a0952034c00b1b0e001c070819319c2021c04280bb1b223624933876880bf002c6c3800701c2064c67081051b1606ec878401f8016361c00381051b1606ec0848d9d01c2032c0c98ce100b6200483a8715007602f403a40018016361c00380e10196064c670805b1b2a071c0008d930212367400f8d8f06f645340388d8c803f00046c9819319c20a8c0034001803e064c670800104fe09e408f8d8d0412363a000c00701c2064c670800b1b0e36540e380011b6a363a000c01f0326338400080391b1a002610480070192017a000c00b1b0e36540e3819319c2016c00380e120ea007c6ca800b1b0e021c00080091b2201a46c6820b023e5474037411f800e03240c98ce104de09e41328d8e80df001c070819300da3382034cd9503263384004800b1b0e071c00380e106e6047a00fcd9500d2363c00f806f1b2e00340438d91042202246cd8007018a28346c6800906d6002c6c381c701c2064c67080c11b26047e0a6906b284d03060058007032604140b4406f803e0024000836b0016361c0e3800701c2064c67080c11b2604246ce8467239601ba060c01f0012002c6c381c7000e03043ba950681830dac0058d8719e6064c67087150506030200fc00b1b0e071c0c98ce106d6007c3868d9280e301c440090790e2a000c9fe806f017b365c23085b91b3101c600381091b3a002c6c380e10326338404380091b22053494790191b2e1c6c9fe4069801609441c6405f85120992005c00d0042054c02f8d930016545c6c7400b80be364c179819319c209e40058d99001a00840a9922306d6001c0708f330e120964a2f8d9708c241c405d87750e2a539c6c5405f80163664006802102a6488c1b5800701c2064c67081091b3a118400f8d95070a363c13d80750e2a41c43d2401fa77e001a005c00d0042054c91180070196064c670800b02ba16e4a1d810b250e5372005c0070326002c3ba81708017001c0c9800b003e364a005c00b1b46064c6708d9f08d613a4006802102a6488c00380e101960c6c08581fd050601d438f87d100be170c6d085bd0dfa436202fc1831b2e105424f400b9b3e017c0058d9280bf064c003801f820a05c2005c19319c211ac274800d0042054c00380cb0636042c0fe91470b8636842de86d707fa36541c09356800f064c6708007003e366405e8d9d0016017c27084e31b42368c0df81c91b16361c0ae8d9f08d6170c8a3405f803e36640c98ce100e2363c005811f1b0e071c6ca802100d223d46c8805f0e2a41c4457411f800e01c46c782f30326338413c800d0042054c1b5805f0e2a41c412c405f817a367400f8d990326338400380711b1e09e4060951a801702f46ce805f003e3664034800700e2363c179819319c209e444f8021023e36440bf8d970076119c06088d30e2a022400590711b36094c26d88f506e236520bfc01f1b32103400f911c823f02f46ce805f003e)))) (q (q (ReplayFast.packedGroup 6 0x9ec78048939a7e34b41388d52911f0a0c6cb488588ba3bc23a4c2a10e9121c681892ae8cab03ac879423585423d5a06ac2751cb9034e33b86fe818b1b042a44067a38206d2032cc851cf1018e31e868b0caa101a00ac063111e0194033872d2812274c9c990070ade0052031c89d00c6184c8b5406381aa034c43883f9113a23e46cf88f30c2a0f641cc806700ca018c44980c5053208d444283231b4339ac6cac3751e4d031606a80c51b2923e643888f89b3f2274308916a90e31b4c80380d30ade21c42c882f5078200526cec3c105e9366e79c8e749b3307b424a4d9784ee34fa693c2771a4d33de67b845d1ca136561e383349b273ce473a83711cc1364613f8d409b1f321473b4d8d9d420dd4721476b9ffa1dac0b44d8b97de471c5394d898c6618e41889430971b2e345bc84f317052e3627784f517192c0e30889b7073a291a57ec0ff02ce51fc2a54af58c8e481a4e6d065035b06b431148ef91de27320cec19d1b7526564ca819b0332384a4cac001032e371a4c2c9850b3a26520cecdb9033a065c6d54a2595fa289457a4abb957636c2143c287009201fc06494b885ef0bc417b8f62893b37947d8849d1f4102160428b029b0f15fc26e93bc9ad705d49bc4193819a064a6b3c325064624026a2cfd50a9133ce7b585511ecd101e2038c8299c315442a78f7a990b32142ab854f1f1932167c785511f35320e03084cf211d31561a38390988f0ffc2018e6a988b1b0c609c52d0a5600c2605c7010b7d30264d2864112ed2f861409284978b4bfc06e88e4913f191c44f4b858bca074c2ee4b258bd615d2006c7030bbe00342ee4b078daa483257fc647084e4d2a287c50f0d3525064b581ed17d11da63b493e51281071e2f982ad0c69070e0e181c10376071c74c41c395fe06e40e18e4c95ff50a471f4abb87fe0f3c1fe8dbf1c15298e97c8c64947b3d74127838e8253062429681288777075c1dd9478901f2f04602842918251cbe397880f12b528962ce8b06941b167462e4a078be217cc09f49d586ea3be208dc063008e046a3abc75713aa08841118a5093b3387c71186851c4104c606884890b16163480786bd0c7500f601e80e7058e04c24a9c1db215d04c6088819b02611dae0e883090ed60fc41a386d707251e8ea3c87a301a61dc49d54941806e4a12475c08705e24242472c1090a3118ae31592d284a3193418f822104a1234e2a6854f1ce9233e25b92770965232e36b85a90e05230e2c88fe6915f513c35e8c94865b1b14322832c91571b145ac489f89e61a4244dcb1d1709225e82a902a90ff4ae4976820e90f703fc89448798eb6089a439c0172865216661e86411811212627a92d49087074417a484187a21e5241ec3f706124ca21fac4d507e920de13391cd060e0bb2419c63d0c822b92411c6530c7a4782341c02d003a051a340c6831c4a1a04714479582ea14843ca916c903b02f4189872c8e5f203c3974237845608dc0184817a03e5202071c0e323c920561e8916c901f0f5c1e889528feb370c3fc86c7084a13bc2b3885b0ba6067490a47f3a8f240b40c547d183da47f23e7c6c70d92272a3e2c64515c91f06603863d18111eee06493af27c11ede305812708391ed65b4863f16e51eb6a0d946c8f5747a41af47a7964a38e23d2c3d71589048609095188f4704940c845598a4616742ac479f87ba208a3cdc4f509e2302a09fc135027e00c23ccc64926010036083800c8f03158c51e477d85e623923bac6cd25e51dc6241946e861b018c186476f81da512a3b5c309272d166e26f859a8ed3065c44b476780c6410a3b2c355231d1d8e31f88168c4b1b7c312475f8c9649c23abc35926c91d2631f88148e8f16cc9a1474597c216645eb474381f245ca399c05d038e1cca39fc051081e12bc22042d989a60b6239ec58320211cb635c92ac817702ec6b5846308be116c6b440bb81761cb423484651ae51cb67d0846b1acd02ee05d8fa28e571adc35f82908e4f0c4c13547258dc643ba2a9c55307591c7e2888cda8e1b1664928470996a21f0410746f9903613d43fc91e125b2172a352c83f0f1e45b232fc5990cbd1a8e2d8914e8d2f191c8ff420d8c8e0832337c6c711b9188631092e28ccf15a48228663a83e44ac2a3466184be0e4a32fc3dd1f9519762b590368cb705d498e400d89b20032310d0310bf502ee05d8fb88c373a6c28a85dc833f04bc0cf4605890610c425c40838106016c842417ba2ca41bc0bd45c98b66162c2c381d70d721c1a2e1c0df0b6219bc2c5858722ba1ae435e930b0e0e1fb431d45a58d8a1b1c5e645798c9e206a2bac6390c661556188867a8aa7021c84f454380aa150a280c2b7043513fe1c883930626095a266c31304d9131e1e08a62894341343e29152893f1b1c37190ef260e47f224ac561100512463268225100e1e0455d85fc88f3179c35191f30c6911de03786bd21bd10362b0933888130f5c3794401a1fa18e21fdcbc517a6109c60443e18c7e4e321dec6df25a101a62f5806f024e486c105804f05c201a21d2c8510f221fa42bc83a88713062c0c881d90b0d0df61be838914150e8e18991308713281c1be842513f90dfe02a912686fb4a5c503437b80a2449a196c6e310350c3607f86a485eb440c38142cb80b609e41799074858b07440ff80c907e10aa641886a90bf5) (ReplayFast.packedGroup 6 0x1de42d280690c8a20c43eb933917811de600985a500d22f345f88bbf1606206c3fc87790b2216a45f18561257d1de60348bbf16062fc440d882723361944385820d17c51c2e2b7870a8ebb29c41e38ad08e1716a4385472591f6100c8d5470b801a186c35c9200897f0a0c69c44738da615bc006442d868e4d5a009c013179d0d165668613073a27da009c013068a10b423984bf0c261c2c567839d13f11c2e309870b053e05d42b08784853f0a7c568470b8c261ace496839d12110a7614e8ad2897f2afc309839d13d111ce1a2842d0026184c5c08473208a157c25f8bd912c22f5c4fc81ed078e29bc3268521863e127a25fd0450abe2f944b381750f0911ce3098b35073627fa216cb8108e6004c1a28bdb27fe108c2c88b351082259a211c6d32322210c8bf434580260cb61e48ad50c260e744ff429f873a27ea14ec39d13f905e62b7938882ef0b04a1e830f0e01007e326863f14ed004e5e784730b4a2e041968013003e2f645ef8acf14de08943228069105620d456b86510d662f7200fcbf70a420d14a118a7500d2206c3ce88350ef214841918d971056477c0448471097e1944274903323360f3c2c88405003e03cc0bb8179200e157c5498421084610b425a809305a60b5c14e829f044a22343854345a84601a45398ad31b2e20ac19f883f08e219443c79033079e362c57791148027169419680690796004c5ec8bdf159e2584322812f200e0d0e2af88f280270f2c2d2832d00262b644b5812f07322cdc9ff8be912821c9480340138b4a0cb41e5875d0a4201a43228013068605d441f865b0f1e1faa1a1c3991259004e1e5875d0b4a21fc0ba86450a4201a441a883f0cb6202c38987e70f1e16448bc919b2322022432883cf0d16502c1d4888d0d620d141a183250bfa17ec89e801290ff0f2c4b3475da5322b4c4b2839916664ffc5f1900703da1c962af84a0865b0f1c3ae8bd917be29bc3228323065a2cbc1e883c912c21c949fb81ed17ad0cb63228069208a157c1e48961065a20ac3fc86512336164410793ff17ad1d764618bf715ce19142908069107e1e3c43f8ae70a420f240348645107e1e3c1a0891f1056365c3ae8fd10ca211c44b48aef853618da573c6450a4201a441a883f10161f9c3c78ae702ea196c8bc859108e2466c8c88651079e47841d484e90d62464c2fd4ae780d219142908ae7208a157c1e48a93123e10848ef8aef1b2d2b9e1e48942918714840348bf114e6508c41586512336164432d8e2890ff05d432d87eba60e45b23c2c59310fd1d762f486450c4a471c7f0865123e11ace3bc880b0c8a3f242fe829b0bce18d2311cae70c4511ce2398bc08d4f0c3c10c8dc7285911ce6d185a50d662f245e6864b0d4e2f4429188c308e61e12353cb7b17921b4c33282072336184c0ef8db905360c3c8e683f10cca466c2c886d3040e0f3c3ae833b0d4e0cfc56690450abe0e4c0a487eb02ea0f244af475d80d2444a359cda30b4a2fb4359875d08562d623aec75d17e91ace21586d30cca081c8cd8613079e077c6dc829b061e0fc45c08e21100a20343c787db074e4114359855f0a6d3886215864b26be180c2f389ff044618cc7108ad49c530f244b24db9a27e36e40114e21868e384e6e386c296b32d645ee49cda62a2f2a3aec42b08e61d7499089cc9c1700ac8c44dc78d724ef46c391449b8b076c17a4da39b462f026cbc82b2642365a6d1cbcf17b62fb4581842b216e2a4a581c6470c962fc247ec0a1096d12462b785e480d301a436e8bf882ff13942de40698da64b8403486df28322f440bf8da31b8e46442c885a917ce0f045888e0b1c7501a636992e10da601a46e3820680d31b4ca0c817f1b4638fc2c885a91c26124471490330ca20f141e18e4300d223f46e28bd291fb506458186e51c42382c1078bbd14da1ff4279832311f93886372891f12ba0c8c27992bf26321a32034c015078a51ac2f58e3900d12c0ea0c86ab16062f2ca3085390fb21c4c3cc44919c7e384c0bf85a90b2250646d186e51c420f0c2488acd12be2f345e58a6d041e08946fe87f88923371c81986511c7e368c71083c31c2605fc2d485911c8612446e2cbe91c1625aa248c17f0b521644a0c84910dca382c4b28dc5123d12465f1946114e2124441387989c872b444968ad91482083c98c87989c171aac0978e0a9c7f371c8c84e3b878a25a271cc06f08720adc1da8c449c531bf41d883969c4b00546098e3b0061388e2d486bd0d6e161c3168e1e9c430f146d14dfb802a43f2006c0150b5237ec0068e1f8b521bfa6e3cda307ce371c59a4e138782368a705c5392076083a6e3c3991b460f0456a4dbf890e0ec431b4dbb802a08b440885f1188936d60ff92aa855f12242e1417f8dc205fc6d1903307ce2cbc1cc8db482ff1b849fb8bd70dbe2f746d186510cca2f7c15783cf07ce2cbc370817f14de0f1c6dd417f9b461b94370817f03da0f144b042afa3221b8436f8bdd0cca2f7c33893f717ae368c6df80c703a607646e382af14de0cd41e28323193e07b44b04dc78dc2368c1e08acf126e4d6a6e2c799044a37f44134dbfa7ee4dda6ddc399159d36e62f88ea89b6b0f045674daba63208326d1c6e31701367e3df847a9b2f1b847f24c85885e15124ead0630ef9274e22e8f4491f3275472b8e5a91e7147c337489d8502)) (q (ReplayFast.packedGroup 6 0x235606393309193149436148c782ba0e4a211c15107190f961f183e501bd051644d8422826f051409b4437886e151c2a2842f027d10de293832d027e10dc2a548c38b7a07642c648bb91364b0245cc4b70b0e0284315437b89660dec25b48b796ea2c4244dd4470a8d22360ef80de911704640c84137826e00c21a9c35327cd21fe2058c8290c3191c9ba48418dbe2eba3d5c51f025e1eac29c4811847206fa400c4a30d851fce4e68bbc874b0f749f7859502ea0e923f6c64d12751fae24586328f9b16743a2476385421d8a3d0c47128d911e614d84788f0f078ca118bf08ef7226c1e88b1d16711de610b82be8ebb1b1474a47518b6e0bd2353c4fd06d11a8e10386ff0d4e36e232ed43f0e01003600690068b5f0cb42a3434587d60d1481943eb83be2c641f843458da61bf4a1f80d926ed0c86064915a85fb03247ff42d783a2455a169cdfb0c750a762d7870283df0cdc176400d8ada0032031c6d32336465403182f483cf15a480341c594ea089456a406780f61102005c2f500161c0a031c0db0ced004e9ed865d027615ac0fc854b0bca177c02884b12186019a006c00d0026018c1a2400da16e003200fca0116210036006801327ee07bc1e280630da64e042d28613053a0b4c1e18747038a007c3328dbf040d071636986a300d220c437487d70ef60a7c0e281e708424fac06f850d097648444ff42d38c260f1416b82d30c7e2c444b48be717ba04bc0f6832110310b4e1e280691062206c3eb87f907d60b4c4b3812f05f90b4e56782d312590fae5688bd728c247aa16bc6d32702199444583c3040e466c1f5875083df4fdc03180130b4a01a4309829d05ae07ba3a8c5b701964f1c27d4015802a3512390c015188918ae00a8c128b9300545034237802a08da09fc015027d04c600a813088030054200428b802a0a2a08fc015023d170e00a93b683e300540f84521802a41fa003c015000d13f600a88d489f700543a84181802a0602276c0151ba1130e00a93aa894f00549bf44a3802a4e8a24fc015102111ce00a901a88470054874440d802a43821eac01523610f4e00a88f4875700548ba435f802a3fa206fc01501bd00c600a8030865b00547ea42fd83da01a496a862b09d205cc1cc82fc864340ec8a942d383da454a009c013179d08361a486d31615004e00685a500264fdc031820d17e225ac5f48ad905a60f0c0f142d3825e01a49b0420d8026018c9fb800d0b4a01a41698645108a1f6c4b38be525ca083217ec069108a1d4c0d280930fb647f442d88dd23d61644210851d267e12d4597848708fe120c95e420da16e01a40f682fd10361e7436991fd0b2208341e1877885fb40e499091e085a7004c03193f7001a16940348be325324d3c169883085af0f0c00642d38786508a155ce130c71083632886850e0e0f3c20241e38c9a191453c406387820032009c3c5001b2f3c5f68b81041a018c00981e3001a184c5f282ab0c7e2fd2155c56113fe0e7456a8967078e07b42908a74801b005436986a30b52003438191950556494c0f4852b0a1245fc211815d03a2184c8ba84bb0e5a543422142ab83ae062c29687f283d316a4929938f0b15078e5f6820d00c6004c0f1817d03d2192c5e041e98b4a01a40f4420d865a018a0f7c1ef03d320c43eb81e882fb0054332888b090e05f410682af0b920aac25190350b850abe332848702fa339410c86b7061e081a106c01501ba032c06d82ae83df1934a3941e9978210345f241e78c9a01a48ea41e38cca16a470f8e2321f21ae436b80230fda494a031c063179d071648f92e51481018e10684971702004c2d2806908e60b5c03188c9118e2fc45f4894112d6078c53c864d103620fc374879d200e1e3c3aa855f11f6127c8fe8321063a16442619191219e0f3c0e284a70755078e4b58069078e2b64097851f0ac2206493788dd0fba13a431f875517f606942438093096d018e803855f08e60b5c1068b81092e004c2d2806906be508c40d88450fc2209c3ed81e303d20c8c8ef882b093e13a427d865103da171c0f3903310c20f3c7a98421104a25a48e3806319e907a61af8a7483c701a4374877b10361e742af88b7117229c44b1832323be20ac32884c520660f3c9f8851f03d2078c46e84fd03de1f3416982fd10010d7e2d28013041a2e0423982d7200e157c1618497078e0d7c32283d300d221143ed88191ea610843f58069125a07b496a91fd09d2164441284b32332466a1e9c0690eba258c097933a86bf169403488bb17c62594569929903da0cfc937851f103213ec27688dd0fba1a1c3d087550f0e10140d2835f07a60f5439047eb825e21fa16bcbf708e616945c0820d0796508c00987eb200e157c28f806911ba233421088410ca2466c2c88069106a202c374877b10361fe4803855f0796223419191df09d2209425d809305a60b5c150822507922c42446ca710b9613a44128a771d3a0d741e48a40908316940349423105629d23f5c3cb284601a45f18a730646477c374884509d21dec3ed83cb14e615847a98421104a12ec5f7809305420b4a239c47300251e16243858a8ef301a44158a408e1745742c5420d97ee1de432280130b4a01a410685910b52206c3fc8785177a2f2c85b92be841b1de432280130b4a01a48cd86510e16206c4138785177a08345e54785a16e) (q (ReplayFast.packedGroup 6 0x1924323864514fd2a165428aa30c9e305a542c64b0c9a2a12628c0f10b263142639c0f118c531be6c8874e982b13d42e84b8b97162cfc60a8a7f24163062596cb2d1a3e2f448fc8b7a94c7298c5514c5996b62e9462c8a9723f23172531ca6316d12fc65f88c3298cb30a42128c0c9803109c2148a7c976330c42128c149753109c2148c008e931d241fd8c5a94f329e45fd4a6398e630cc637920b17611d2662d8a6317522a743a48c649b1b19147104c25969630944bd81751b19351e50985951421210e0458091018603444214d2da3ba37ea674cd4719d12cde696828104f63bf2598cb3716622caa750cce304f6342a696cd2d04e634fa5e3cbff178e13cc5f54e9d89ae145213ac27519c5354602b8d509c1f383c74e845d08ce3e2a707cf851ab611847c14dff99ce338c22e8db30002383c0cc8dfe9c6b48f42ba4e2f9c5e38c422e8e349c23119c2308f709c1f383c22e8e109197119c4654a0f9d4213bc27a8a0e9d4328ac2788a0884eb067413a8d0a9d3b357422c8d5e9b3f367c39a463b882a18ea74cc415235a1fc274ad411249a0e5a598c4f31661396e1ba8d019a02396c92e8d029b5f1f3413b8e611a9e3ddc22c8d4c9a7b3984694429d9a7a0a723cdc0c10b3a1e6a39cc12709da1ce2169c51509b2148406882d28c7746b431d4b5986ea2d621bcc3792371350e1398d429b23001431a4d6d9ada49cc6bb49a5934a2cfa474c3110571231645a8ff7000a17c480b48b58c6a18dc0488dfa916722cc4748d2f04f23c22459cf311b223bfa453cd2f1e36118478c488380aa110a431c8c51166229c44188631b5e22d272ec6091aa1351e13b827b1a8d33a667482831cb93a4e749827704f63552749cd4105063cc2433c86706ea0dc473b486790ce3cf273ecf2908ba3caa73ad32f1ab31d1473349d386ea2cfa3e6c9d30f9935469968442835f06bc6e44d3985060a0413d8ef69a5334ac69684591a511f3669c8d3e8e8b1f343a2859317d506b60d68e9c9a7334e422c8d3a9a8f35446ac861f1a8d398613d89d393a6119c2308f4293a7274c7a44035806e00d40004e5d9e423cd47964e299a9a11646a74d3da53e38a2674cce91a79396e233845d1d05204e409858e9caf13d47104e5181c643fc0004e2389ae177a060ce230181390e35f841e9c7f44848d6919a9c772e4c1508a889c7310a49a4921e9c534bec5ff417fa7da05fa060cc670b3a0302711c593018129e65ff8bd3166e2e0c9058a789c43414c34843e18d8a0f825f3ce2117a215845f34e218ac615946164bfd97a22ff416a8be69c3f10a49a692e28b0b1f542c985849197117475a4813a242107a14ed29d17f907a614e86d7102616a470f870b09be123c0f4802d0315204e1f388ca8c47201c409862320c9384e0068ada9b7309fc5c34bc98ca62dba5a4c1af0152142c2f24a8d862a1c02541c947163e2d245aa817527b10316062836894ef2a0c54692e714ed2d468f681411791260e4bd8b511305320e1a6834b0c1610c421c8030979310d45e48db9190615226fcc431098537b62c181d9211537462778ae49b8f300c2798c289b7f40440c24d1f801a2f5264ad245077d2f2664a91ed1792347a20bc453082e15122acc6cd0ab12f8601c8be097e700345f94121870204826dcc52726f90aa636282a8970f016c83a481f8dba207a165c0ed05951d96013876482f7044c0bd48298c9620a23dac7b50c8a18f45b34a8f9f523dd43428fae91bb036c46e45418d8642642a093f894a71b042948527093e0da24d4c7a70c9a294a4d2c429167525662148427170d25465478b52816725644d28951125602cc4d44c3d953a31945b08c6701662ea20c9c0cf0325210e28c84b4826f1b049be834b026e0754261467990861c0a28bc5170cf12e6661f8b9b24b22a42547cc3d18822a3c0598b988cb7148c2ce865a9b5b4aac0ed816e9b470c8c4da48e38c7a238a6cbc65318d9045e0b8811702dd19e626c8678928316644a04d8b830e16325dbc12f162129865308bb69a1737e46d68d0b1d2527c637186df13e129765c98b4d1862496454440f18b3a03c2094c357025129666c58a590c7e29726c5c6430c9a2d9a46fc42b242d129625288de934f1b744d34d45a6f62a243218c30934f1b7c4d34cf5884a216a641c52906bd31de0f68f0297731b8c36f8bb8988b31145fd864314f1311631e864914ed310e35585369827275c3784bf1884a305a5f7c3c107e5299e37186df14cd2f66065833490b30fbca54483390662c423e0c7c10c8e21625dfcbd9177d2f7e35f84fe97bb0fb4336923a845f14a41174bd98c7a1924553423d8dba1b7c63b422f847a08bc0184bd7865a2eba5e4c5ed0bde04da5e0c4bb079202a25dfcc750c862aa228bc0c901ba145a5dec8cd06712ebe09f93f296eb13946434b599bda360c74794151d812cbe8e6939f0c692c76133939f24312c669cb838c961719045884ae792122b9c4fd4b03a5e20612577cad709752b9e2cc820e95af143428280de9527032c06d81fe853b1b5c1f7829c80270f140094a73825e19ba538c64d0c7e2a9a537c62b0b1d28361ff85cc940f1b8c8fe91e321dd2806017801d0491273662b8819185d2106371884092d302f412b49619ea628524a0ca0d188524ee10c863691eb05ac0b780471fe523768c5941d2515) (ReplayFast.packedGroup 6 0x1aec19d80b323ba04dc03c867307820fcc1e483c717760d0c360877915061d3c1a6834b06b209bc3128a79053a206c7898d651eb6209c55680728c4b18942108f3903162eec36d855f0e9e20fc4188fdb0f1e1f5c7608f5312a1189679c83f317760d0c0a9848d02d21266549930886874b841a1407984220da41a586bf016647741e383c907820d2403c822798623be431a93cf1e3101e682e804b00f2390210ac6450c9a24aa108c61104220f045dd8141025602cc1f983c707921d3c11382150842220c3b882590dea2a0c571421581660f1c1e4821520ba01f425d9325097108561e0814104222eec1e3874f044e04ac05983f3042a12cc2468471053a2ff43f78bec842b0f041e4814104222eec1e3874f044e04f4099836301660fcc274926902a6008425c84d30a3223940648299057a09b410a8a8309324c240b744998256157c36c86c30a3a206c3378827180e1a2461c42278ef61e9c58f8563189908460a080b323ba0f041e383c9026604f46fd821120ba01f47208f2b0931084605983c107920f1c0a0813d0266089c8ee8dfb05324f3c77c8211005e1266308888287534f3c10843438ef61e9c58f89a91899089e7e78d2d116a0c546c84211952a0cd408484ba81670f1c1e483c10c220844339862506d21b0419d86bb069a1b6c3bc856d087a29840598bc30f421262059ca8517760fcc2888a6111ba20fc3c78fdb087a157c246905d02ce0a5c0598dc107522eb42888aff18022e347c240b38ce62eec1f980b30686089c3b08c4d1331189610883c70c220f04095814114c21d2453c8bfd14ea2fb414e86248e930f241e086110282298421e82110ce60f1c542851107e604f4058848d02c205945c8844f2242114c06e85c5005e0b043a48aff18b11236707844f08a60374065802f1e3508461e38611150a14441e083f30792298410883690d821aec35f834b069a1b6c77c855f0192036406e82fd015e062c0a9895b1b623b0471a854902d20a3c46e848d1cea250a46ec6c5171e3b1a246c83f10623f6c3eb8343189a4b9c4b843439306251a108c3c107920f1c3088a61150a0fcc095814111ba16945e788df026634941a186db0d7208440ab8161052e0a3c72142118be600bc7278575091a35640b782fd1ff208446c84d59a2ce44ac0ee85889a4b0f1c3088a8511ba0f240a085a5179e237c09583c107e604f41a1862f0db63be435c80c901b203746da81430b7a054c760828f1ab123763088141087a0f04530851107e604cc46e802f08a6383c0b28b91a66a2e447c2845f1f052e4622d84651f1523763088141087a0f241e083c714c214441f9813d0c5e349431d8ef91c1e036406e82fd279e055c0b2828f028616f476e8e250b8a158c5c8462f9bf618bc04788b48927124c96488dd25853b5e0a981689d9b01ec14c4e4f81ba032c6c883350423084414c44198832405c9ab4e4399ee365662384031b2933de72683751d99331668c8ed908ba3b5a629ccf71c9d30c672d8bd3998a3c6c18a82988d1b100c3464887972630d4618888715111bd61f98a830e9e301c37a4b2d965a2f4a603cc3b25ee30da596cb2d14d930062148959084e30048e38c0696fb1ae435b841e94d71b04721449987e6144414e8bc31f323e247ad8bcf17da314c24c8b7d14d52f0e3bd83f3053a2f3c5f687ef1f1210ac5e14b998476049a299c83510b6233440585328deb2eec40d86e910a21e5c5cc93990de93d062f88f2b84b23b2a5d5cbab07a22d8a778c57501ba3be272dc0c9019619ea317c6731bf618bc0678ef09bbb17c47954cc586160cd2660c2951c1d2e665cc8b5495071b145414c7380fa07f40b74c518dba421a598cc5118e50ad615a8eca96572f3c5f6901314ab2954301434380d20d0a52ac42b101d237e0348a5512862ccc59888df165532ce72d87cc9913144421e8a851912274c03488f293a71f346808429084a274a644c511087a322403485a50fe6257c96a8bca99131f3468083751676109c5a64c7f8916107a61ec1d11b5930964558c36972330945c842279dd6100c7b74073807201cc38b875b044e46e41028f411f9e3d6a388c74f17761ba43cb8a5d17da1e9c33983f316ca31a45d692590ac62a943888f9c97eb4d4c80a8bf5085230da60dccc50b4a31fc2348cc0981f4d4c80a8c53186d2c7ea3b83d707b22c7a541c6c7196638ec618495192a22a0c5cc9303186d1fd62f4935317e917a679885e9133e317c61b87f518352e3e3638dc719850b26339829d14ea3c4c7ad82c91bb92bfe5dd86c50dd21e5c42287c9187a2ea457f8dd71f0a22ac24d8c1a90271afc36084151026114a57fcaff181d29a641887d71399256e36e86e31912256c5c7809714d123a631c88e90c653cfe09384ed1b113ce606c80c71e353cd635e8d2506593c067c98f590c3e3e72169d4210a2a037415c82d297b303745ec43498692130c12c8f009e631b149954f2d88ae452c20a80dd12753cae9d686328e5f0fcc6ff872f1c1d3c866b0845d1f193c6e19a945c9e333d7414c4f039daa3bac3428ee48c77113c9e0863a9e031afc76584c2973b1b843718b9c97431b843718ba09dfb1dc474b8030918b468c4624ef98572364277bc48b28d93bc62f888b5202e19ea765c4850c713b1e36286c718653b068fb85889d531b8c5d94a85950a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ddc8ac8e0e8f2f031c0658750888b08e48768445005218ba3afc98b130225dc3af899a8ef736cc70380008cf3402c33c44cd84da1334546424f9fbe093c380477981921c1e1f8865c85730ae480e80d901ba19c460587068e07063c0eb81d90e051ce6625804d004202a425980cb2619169611d917b173201541e0814102664a842d287388ec737bc6ea8cf11bd2379ca4d8dcc8ec332a40348cab08c231ea3a4d09924c51cbe0c9862b09151c46220941b09da377237ac62b18fd1ba6212842912e1176e1a38393217a176a365c02908864faa353cdfb1e5600c22d2cf5d203a4f342d2838c89174c4c9f18588880300c424584008d4722d40478dfb0fd600c22edc347071e45ec1e090b10bb5034e2db80d28d1b1b5c1f690a28c5f08b43158ef7093d176e1c985a582ae0a6200aca53002a1b0c81486a68b374d1ca2a453589ca15d2294c6450c9a2aa2287ca851035124e62d8649152d124633286a287eb51ec5d543a9a74a143a164cd1d1dda119c44240a5814a016215fc4930f590ace1b1837e84b3193c4b84227a39e373c0b4421990f21c5a002c613000908463268645153907ee0e78662818b03142a4822d04723cd2084c5f30c5d01ce9e78334800b0f041f98073000a1dec084861103f608442b786db0d721aec2a3836904720a540b681710886073ca1b4211878e0f241e0836700aa15bc0a0843d11062d2412c82c883f718441e383c103f615bc36d86b90d76151c1b4823905a504261e080050ef601cc1f983c707921844084821d06ce08b411c90c90ade1b6c35b86cb042219cc9e2829d165a3e2471685351f39084686487870ef63be406480a90422194431a829b0b4a1dec5f680690dd23cc43cb86b1074e2e02108c5a50f0e01a410884e923c201a44268bfe842316943c3806909762caa084c005078e18443c383c100e604242b786db0d9629d433983f30ef60a74664806917da20ac5c18bff0ec62fea084c005078e18443c383c10ef601cc1f983c909221b6c35c86bb0d9615141b485a502120a3c14b815702c2177c2c88fcb1c862ce2084c6db0d6e1aec1138e4f0aea166c31a81091eba0acc2f281919ff20a62002c3c107e60f1c002821d045a08ec11c8361043208445dd874f057e29845418191224e1b645fa871083230f04002807314c20fcc248829503220d0e1fa844e842308640028361047208ec11683c107e60f1c10882d314c2124414a81918e5e064479042d3a24e0d0c21e4219800a0d9c0398569233d0016039821900e600149c384210c220f041f983c7079201540fd8141087a220c530802f005a104420782590ee215bc1c48a83169212dc28585030e220b4c0b0829707523b72169ca610ce60fcc1378f391e3644ac2df82ef1c920b4c339856311a6301c7cf43a98ac63092169cd611f1a39dc6ed8f9d099e211a0fdc611078e0f040a08529087900160398219000a19cc03983c107e60f1c1e48a6103f641740b082d302ca50ec08185df051e0a5c94484d71dba145424b83a883f70f041e3861100e607ec530800507e61234a1d868d0bb6306c39786f50e211cbe7c18d5b08c63e1a37ac673032210a46038f9c8d1b01cc248863b8bbe18b69d392aa892315bc039400580e6001410cc3690d763f6210acee108063d92002c07307820fcc1e383c906c6298410c905d02c2001425c821505a500160b0905d082a001416981650206134c28a85df092e0a3c14b92891dba0ea61d4845b026d0ea67c18f891e1a375c7568f371dc2018442742d382c21242002c4150122011c72d862d000a15bc0998b9100623cac169421994c20fcc24683a90c7618dc7ae8219060a0a6231dcc3109b217cc2ba43a987e62984246859b09a6042435b8fd8821318d41d48f5d0a2a042414c43a98c6a3d741d482988b3718b40028c3083f715a40fd40058b36001412e821a8a533d04441421582ca040c74e85de832311a422d8d5c826f3b8c2018f6680e70f041e38073043a0d9c116823b047204dc8ee8191057e0854530852907e62a0c339874f1776298c5f6888718b220d42b3930509ea1c4c3468d9718d114a63a78bbb17e90856196936e832304dc0398361047208ec1168367078e0f241e08191042a449c1a1c4430d6e3caa10ac21506860e9690d802110490d0e4b38b81166a2f6c5fc83a517c9085610e8a6104220fcc66092690042390490d80c9020e040c5d1818f1df237fc2f382151e62265a10ac215132d0646039822d04720d9c79a936e826f01cc11d822d043a0f041f983c707921444542813717760afc3398a61032210f43fa8a6317da316444384f5171610947c2419187820f241e38073047604dc1b3822d04720d840c8887308820cb484c86d90a8d064631485110a92462c00a85270a5206440688dcf10c6115c14a872e826f0f1c039823b150a0f243148511047208b41b3821d07820fcc059813714c2256c46e8831101208446608bed14aa2f3a108cf2d0be218ea09bcf350a9102ce220941b09da17c477840738166477410883690d7e320c0394079887237e2039c07904220da405991dd026e19cc35d86c107820f1c3bc8bbb069a0d2c1f983c90e9e0d0c54186db0abe01cc035905d052e0a3c18c86250842012c0b387a309da36c425b883109d21ec423789668c4b12ec25c926902061482039c21106d2) (ReplayFast.packedGroup 6 0x2cc82286bd091605641c840af817e02b400283470daa0a441e386110c262a148bd80af043a08b411c8629088a41142af8289052a04241c9838f0d8605248b383cf275e40942f381310b1216448de814d0bfa201479887df0d421aac2ae414d82161b347e5869d2149042e5f98dff133904263158193273503c61b385da818b0d1c8bd822d047608e400a40bf815a001482280bf015a001406283470daa05641448392817f02b40028613017e03140dd93ff0a2204cc4088611087a0f1c9ac86d528a604ac5d1834706d609bc1ac85db04be411420c828f0abe058c0ac810b07220f3c08481bf029a206c534885107f603c49b99294837f4d645d188f3186a301c5ea854918810426339810910b6301a0ddc1410189042e2da867305921d1414e8ef4821335bc7008de2818b02fc0568005068e0f1c1b5826f06b245ec10e822d047608e431486130daa41141488289052a157c1c9838f22ce064c00a843d118e03146718dff073e00d474040c597464d649ff8c0f0ebe26644b28d970a1d02fe05f8367015a00140df80ad000a02fc1e386130daa176c0598133021102fe0568005068e45ec11c86d505120e4c1c7902503b60fdc06e8317116a02fc31b40b384be098477c40af800a0f1c2d2917b045a08e40628711016502b61e380ad200e05640b28e3f0c2200340a0843d27ee184c2888d0102c60b240dd855f015e1b4c1378359049e100c085836b068e0e4c1cf828d0f1a3ddc71480f32101042e288843d066a0534201810a829b1b1436381e8821710f428892a3107e1e3c08585b1189a0fec5d483bd186d042e52e82a704b60a344e940af878e02b4099813d28a6184c9fb90070da614440b2816302b202bc155834707220e4c1f7825f051a050c08586a30dfa05342c542ab815a050430893f71c7e401c3098511001a10f40b2816305920cd405781590abe1b4c099813d02560aac26682bf19660d944508dba866b1b8c19a895907d73204667846119950cd65d281ed12ad0afe79c84cd05320ffc857848c85570d2c2f986c30a3a10f4542866f03d22d3c6598fcf0c6a30e4328854883d34ccc4be40af8c220034803861327ee144471f80ad028210f40b281630592056468086d3026604f41378359111602bc1b5834707220e4c1cf8f5d051a1e2439d9073116a16ec2018596815f02b4308800d200e184c9fb85111c7e050421e816502c60b240ac8d010376157c3699453025609bc1ac82ab0f2e19c419a80af0cea32cc1cf84030f421e346448d4d1ba603a484040af97a60a64017900d209d02b61e380af015a0d1c36b868d102245ec8c380b1043a08b49ac83eb03d20afc30990071c7e0a54144865d001a449c1a988c707de062c6ff841d0e4222b42f4886487d702b41a386d7102245eca0c8703043a0f1c0589187001a0a44893861327fe401c1498295051214442af88c702161fd2056c0af078e0fac2489359057e184c9fb90070da638fc006843d0a22157c12780ad043a0a4c14a82a70c5e25643718c0e8c5f180c40687db115616c453b8bb9064632da153c25b17622fc463284f51a923ddc71d8323084a29fa12dc84126b2096c42091d484b730cc6148dc712fa333496a40ad815e0f1c369824f200e157c1f58491057e4fdc21e800d0c264d641b482270d820cec1a680ad02ce51b4238825b054e10a42138c04854f22ac2d886e3194e32846468c8b054e32d22d8cc4d1849096e9ac884104b62ec45f88c650b621b1c42486e88b632e4c544897d169a38ec1e891c703da326a12dc25b23aa300a12dd1d5185225f40f6825a844f089c1e383690d760d2c1a684cd1e720a640a982f502d216c417e83d4857f149415f918a892308ec8c386c10d761afc1a6860b28da103c24792c909be1bfa1f5c613078e506430893f7200e00342af87ad05550ae603d84c28557466c1f59032815f184c15580af22f60a2411688110dae0d1c1a9838f0c5e1a8c1f7911b01221c2a155c0af078e1694155917b10220d1c34691a10dae124415c9007051200342af83530fd50ae69ff80ae8557204436b834705561e8c46442ab868e0aaa057d4190c2238fc21e80af057201ec14a83690d821afc1a5834d27d2122637a803085734fdc30990070da638fc2888611283210f400680af057215c41e3826f044e05a41648489112a087411682390c520d841498dff0c561b0c08585e7087a2a143d084030fde38a44cd83fb1c5e1da464b8f30857309bc1ac8dcf02ce057417e82c50912340433a8e0f04720d843e68cb31b760e7c08687890e764582057d0070abe18440069419087a184c9fb85111c7e1b4c1e387030f2e02bc15c821d052a19e43facdff05921d7c3d087ef89ea13c44b74679952619e215cc3c70da64fdc803855f0c220034a0c861306d201cc1a5834d00f60ae43f5c8b50f5b1944542850f0f5a2e846268c388f5b152437086a90dc620a45c445498d8a313441591e114fa2bec543450f973a143c3638c2e8a1f2a1428788270a92316c60b899b18ee2a8a2a4c689105613d454b4489878e0da436086bb0d7e0d2c1a684cd1b123ce414c848902a60bd49e783d502d101ce1e383690d761afc1a584cd0f2e01cc14c42ab878e0da411682390a920ae415587a38d7a17c48fa45498d721adc2a4941b09da18e631c86330ce246823d0c40307fe)) (q (ReplayFast.packedGroup 6 0x7162b0848c821314ec00281090c8a067c5f28b010a3e158c8108c4d0fb21f6c35486a106b5067e32281738d8a047442288310fb620240b986af255d05ce2b08536821331840028b070a7604240e288ab17ee2c4c3e28c750ace1f4c3ee87d50fce1d543fc83c307962ed44d081ed204e083c0cf8c4f0b2205cc3c245298b32283437941c5800a14a40e2864517ca2c0454c82251c3d071600286450d8a047441887d7106a202c80a92af038a1abc4c345298a52176a1adc80b06b5176e3ef86a90c4201a229dcb07187230ac32286d50d8a2f3c27a853b200e157c37c86a9255e203440387ff104e172c96c86888a772f3c32286c51876159424645338d8a17dc68f848d8d9a166436e8add266d0fae29986a90d563854300435b8d8a17ec2ff86e506b61ad208ec6a90d5601a4438898682132c1c215810902390cd6277931a821317dc3228108823b1b5428885f7160e10f408e9007001a157c71f85db07d60a3c3d1411d960e14442fb843d023a0cd42469014866b1b740348335199d123600286c510621f5c41a87130f8e202c45585fb0bce1abc3888be7091a14ec1ae87ac891b30142468bce8e2317ec35785e70a6e1c445e7848d186d047628885f7087a1f7c36e8069199e047463347df8d8a20c43eb87c597ee408461c47ada68a2c023d1c4230dae01ec03e815f071a1cb4a03839307da128c06f904b083d176e3628c4d18721be4615459b8dba1b8c24985da885717dc407842b0b35141e2838b750d351e864559015162208945534797890e209490d88e9003600823c6c48112751dae2fb8af3189a384a29ec8070faa14dc29e86af24951da697a8b108ebf3f5c894810309751ce682c83928e5f009c00b824a8e2317ec35785371809108e1f78422817b0fdc05e46a78096110a29ac5350c651a8e4128d468d1f082c14c468d81ba120449d8679890213642594675a50218d415b80308ce315ac2f2466182ea476a32fc3c3149d188e32886228c9f19143268a4e8c5f1494a3245fd8dba1b84511450186aa14022fac6dd1d5117c63288c508bd30f0c52445db92b22de22d8cb0b15bd166e2138bce893f127c2cd425984b224922d2c64d0c96290a2cdcb0d0c8e2b7a2cbc56b28f90cfe19f87aa892717dc24945018be6140215ac5f1056915e62f88eca8a93149c642452387821daa287c6cd0cbd13ee06188b8838308b4883408583820212266c0dd1649129e0b08afc83731b3438640418372010224fc64b0f89124e21584271a3d0a9e524857915bd0986153826086f70dec60444919c461792246caf526961944a0642ab8faa0aaa245c6e30dbe2e5a23ccd870c65111677d81311a55107635e8bde8833051c0b843fb886615121dec19d1b62338c7e68d0a86c716f49ea84e50d3503c61b180f0874b0c8ca2643498692293c3278ae486f718f4323897486c719243238a568693191c3248a42868b1b8c4f9433589ea0ab65f584f118210496a3c8ec080e3121c67280710aea139406d870a80df121c672806f055a00c4315858d0d3e0494593432f905a038a169cfd722760bb215fc1f503fa07c215cc17102da073c0a941bb890e33942ba8e5b09b2233a08fc11f03750aae621881a854f192c32689b2853b11e41d342619372193c505425f8a1a0dea127c2830806345211dc1810e4108e642e886e83df023c04580c3019e07ba116c0052219089e10885b7065e034427d4211818e4102098cefb1a7609c46a74109983a192c63540f194be193c5a240c58a3e148c4bc40bf8d7a0a2c30540b38f1e2052056c64b0c8a2d12039d02f0d35018e6d58dbc802b0844249400587820f24039800500c60054059814102661b5440883c7068e28f43098611015a02fc12f82891dfa477408440bf8daa03c2059c01500c6001436a8613068e0f1c0398611015a45ec11c828923ba0e3c06293af224e0a7405480be802b018c0398005078e1b541a38a3d0c2618440569007002a5064408813302b20e4c12f828923ba04243b88030802b1b543098347078e1844056917b045a08e48ee8015224e04c411d4063a7fe00160398611015a001430990070da6018c059824f0ee247bc2d98261078e089c2a1813d0e0e03248018bc084c3184411682390c5617d42e14227800a02cc05680730c26093c8f7877106d20ae4113424f868a018a059d3f7000901ce130824f015a01cc1e38f410daa184c14e881102660d9c69680b30bb50a7636a8613015a45ec8ee823a84c34ffc039425b8c9220aa127c0ad00e60f1c7a086d5068e1844803941910220b4c9f5823b22f604cc0ac86610d4d08ee1448353093d07a61648403037f3ddc7088e2880e70f1c03941b789ea172c98c868e80e700143698613015a4fdc8ee81b70d821afc1b183610692362403d848700e506de00293f728321b4c3098611015a06fc11c81b6837f0b4c0df83a50f2d06fe0548e408377129c25b414d8dae2162084d127021200c4098d22b00be0dea084c02f04be1ce410d40bfa45612e2057c7490c1502b61e483c1015a001436a8611017e0d1c0578109026208b411c93ff1d2e18ac2cd8720826302fc05680050daa0d1c05781090bb6097c13090451022056439783908213001436a834722f608b411c828902120e4c3619167083902be05680bf015e0d9c00286d50c260d1c1e385db04c2) (ReplayFast.packedGroup 6 0x192454f472f8ace4b3a246caa514921b24246420984122cba388c7db12de264c4bd8e61084a13c46b446b5837e09f41418d288c9f06741398d0a8bff1b244e745c78cde17fa156c6ab166e193c2e3874501821e6c15646ab8d5609cc1408d168d5f09cc3e646a980b20602351c6b5050209f46ab466593fa37fc489464f8d5222746a14385870a057c350464d8d8e1b2457645ff8d9a301c42641258d8204922fec8cd1036301c95b43398d8e0ce22cdc6cd180e4e6462843398d920ce229fc4310872128a29ec6d5087614fc21988008a771b1c3648aea8a6730a46068cf517c509d69e788c4821311548274015821217dc36a8015004e005c0678275068e1b6c133839302b214a6927836884eb4ffc00a80cf019a030c0458025002e009c04681090bee1cbc583852900fe099c35093d30796051c0ff8275073a217a294c015021221f200ad3ff0029131e36e8112896b0e74588435b8bfa284448689eb0cb6287200ac015078e0d6a24ac6d50db60564213442b85aa0ffc5264427868e1ce462a435b82120d6c1f7ca2707c30e74580417d82fa284a1adc0150bee0d6c1f783e1073a384c1e5892d03da12541eb83c3157d0f861f7835b096a0054213839d0daa1b6c2af92e307c21f5458887f90cca466c2c8820f079624e2213c6d50db6157c1ce92e30faa17ec58a43ef86b62c1c1f5c39d15d90d6e08489ff002a2c1c25a86d50db6157c1ad810907d6274436a84290db6157c084853d0ff21b541f086db0abe28dc332919b0b220f2c107891487d7274451d84290a7a17ea1adc109142d078e0f192e2844f159436286450bfd08961ce8af284430e74566411d823a2332103c39d160905f61ce8ae8808310a48c6804082272334357875c80831ebc9b6846e802b00540208109022617dc0068b0702fa2a643268e1f185505f62fb8615200e0f042af800d160e0d1c36a821d22f604ac0ac8393083a3d74011878504422a1c71c8a9a8227005402083c1068e053458383c90226401c2af85f7001a1b5408486c50c2a2f74103864d0f8a042436a90070abe2f749a98c370bee0034103864d1bfa1fe4332817d233610ac2c886e3041e2552103c6c526a62a2c21483eb0c962a04553817d8cca466c0be822682270054020900707820d1c58383c9043a45ec0ac86d507263d74803855f0bee00340848615083a008c089864d044227c43d141139376299c13e811314e23132089c6c526f6299449181ed140d010600a8041160e1b5436d855f02262f943628a990c9a1f14615411387921b1408982070c9a14ec2994207923e29b453d81ed092a0f5c26341138d8a044c32687c50d8a123461d411395164b8c3ea85fb1555010600a8b0707920d1c1ac86d5021217dc1b5821d078245ec095837f0db6157c0b1815902ca31541c9818327960c4c356931307ee036c21684ff2776147470585710082081c5134041844209f41408a7519d634646a68cfd1a1a109c0898040840f0e7c3c5871b0a5214e43ec87d50f661fe41038ae71409081e0f4842909d2174c5f0846e802b042436a8225160e00541ad8bdd0c9e17dc123839d26a62c44332820723360f9c1f78227055e10f42d2842b0b36329a327ce3f0bee003436d855f1376193451385f7048e1a8c3d18403194a42e49e3869929e21d821adc6d50db6157c084864f06b60e745238ae90c9a387c568435b8d8a1c441ce8adb06b62902388c39d0e22193452547118d8a1f142468af28c9f193c4fd8a13136e193470f464f8d8a193c4d8835b1409193e362852908520fac32689ba8a531b1450e835b1369005608486d5002a401c2af85f7001a0cc412386c50e22193c3ef839d0a52329437c8c4d15e11c463aa87ad0e2237f44138c791c3e286a00ac1090daa0052294c325063e293a00ac6db0bee14a400a87df8f5a0e745688e1f15d11eb64fd8e1f142514a62af83310bee091c3d6864f0a511dae1ce8ad88c9f0e743274529873a1f7c18f8dfd194a1fe442885290ed51f7e5228e1f14811eb63aa87ac8fbb123450247ad8d8a12343d647118fba26c2111cb1104461c42112c1090fbe088411289d08fbf292c11189ba8d4737f43fc85cd0b224d4c36286a3233619943e28a188d471b146fe93530ff2174c2e684e90d460fac80a86dd14391a8e2fb842108520df450e86a314311f7636287c513690d1636e83448fb7258c5688b7f067e2f2a3e2c42907d51eb65028e1f14391e8e6268a168f0b284c51483e113f51d56322864d137d1c46588822513791b9636a896907191ad678582831a611aa644e8d308d431a8435446ab9d8a09ec68a46a99a72349c69146a184fa09cc1408d34896b0424907442b885640520cfc6dd282d04269ff81090186034430985190122022c01480170bee23dc5838443096a235c473842b033d04269ff81088c432f3c61d84f50371180632284f50b964c6434445ff89ea176e36e93dc86b7193424641098c2604220f1c7d30faa3f6c3fc85288213042458381e306b6176c61586450daa1b145e78565091a30ec37c83c30dc62e521adc10906b610a45fb45fb8ff22144294435b960e30e20f1cb070212078c1ad85db88522f942fb800d0c8a1b1429dc1c517f10d6e58381091856078c002864515162f3c5768225064613d46fe921c83c71b142fb8c39085200340f18be917fe))) (q (q (ReplayFast.packedGroup 6 0x42c4824838508fa238c3db835b0f46147c29f4123a2ce057c0a8851104ce032406e830726a2113c2de87b702461ad43a286a282472c7419c815104ce03742de844f177605640af86d50066157c51c88e306b61e8c28f88088183459c0ac815f029e05243e286d50066157c00381c50eaa2c1c05285110182048c5dd8125043a090421c818100da14ac326823b22460cec409825306f6206c114839d0e2217ec49f42299216243448484250451094e7508db11bfe4414104c7ab138d01b62af851106d60ce403680c506f6206c3f082090ab60b94224857a841308244c2406d8ce63a846718d0b006a0b9416f876f00da1c5438d90710f1641841cf87b3025e1f042cd8a1c824b1aa430541238182459c0ac815f029e1f1436a80330abe001c0528511038a1d5458385eb1d32049c1208275091211f42bd8ba31bfe3a84397829f0e8a1a5c4fa40c1a2ce05640af87c50daa00cc00381c5014a14449dd8383106e47241488abb0af500ce17e815d0182099c45140078daa1b6c0e283c30f8a2c1c05288170182001c0b487bb28fd001e3e280c1160e029480f815f22ce048c019917300a2001c46a8a6e8067459c0a88149203e1b540e287550f8a10440198125047500ce40b8421058600541b58033048202dc11486ab073a0ffc498893f289224d2114c90b123624344848335122102de7508ce31a16067410182290eb21d6c838871704a602dc0364123a2ce057c3e280c10abe07143aa8b07014a407c40b84210a221b549978ba302460ce41de8431090a45cc06482670c120ab2242c4111d4110c6062837b073a2ef21decba308420ef2208c38309fa20da091c43108221d542f6801d22ce07143e28b07014a205c58e8e35019602ac3048511055a048a218cba322ce07143e28755160e029480f88170842144436a87eb0a5e09040288837055a1f3c09183bd9472238c8ea835a82470dac2f58e35224603740658337077a24440918c22877b338c3b783bc81830bf40ae82671631029636a81c50f8a1d545838431208a030405283c325be182c21c86830ee2128c242875f02d1121636a82fd1526402c133919b0726121433b44a387861dc4305815126ee448c20d84a2869f0d3c2c885bb03d21f4431e8681162204bc5e8457b83d21aca2bcc39d125911f60f48784869f0b5c0f4832b073a164c567432b8b2627e216bc1ed0fa23bcc3438ede8413048c1ce85931265048e2c9890e81831f143aa86d50862071458380a525be182c21c868305ae03040b4828722520e4c1c6834f275d03063e286d5038a1d5458380a525be10e421883c302be1b5416b802d25be3bf499786d502a208248b392df005a3bf4341860b0fce0a7c195838107060304a1d8a6b08fa048c4728dff130a308a060c57d02fa1b1c14f867301821fd43d18daf082a12ec1708800865715ec30542098c1615e4104848506560e3a3f3d2df005a3bf4305880d07021f9c1738bc509751f9e34187e68183030461147e78fce08946118a251c1a0e7448d44859d321214535480d8c161b542bdd22b094514fe2bd864d0a7e2cc48524809963a099c9dd939f2646032406e8519101215ee0608a390ed6119e233857a901319343f3853f844a14fc392c1e912d914fe29f8a730e4a2b6c51284668fcf1664611453f8c7a2edc34044a385d612e216bc2fd152646f40ae82670cf60e4c1c6834f05ad10e625187e6814b10c42f6841d0c0e053c0af8159014a00c2218c4310a7e10e43f34805850e4ebc1c644338a8a10cc09f48018fea1e8c6748c5e8feb18f43408991162204bc61646af8d5e34f23f5c4a3087e1f7c3f3c031029e0d4c9dd839088cf35b423084671f491f7e2f782310c150cb635e92dd06591d563e28754817b207405e4237846e0bb23e2c6130f891f6e21291d480df17ac96f806e8f8b18449ff81c5079600545838c6b002a1f6c5f980150f8a315a3edcc570f8a2f3494c842a8f8b13d4617899724de2c221fdc56b17ae0cb41fd41c5a7fe07123d9c9d914711eb62f581ba8f472e8c4f68a1f1222196c516479b8bd636423b0c73b107118863c0885708110fae65e8cba845f1524457822f289d07160e287610c420fac1ce879b0c1a2c4a3cdc015161118860e283eb0c42183451c4621838a005451743eb8c4250640e283eb07dd1e1e2f58ce487d71e1c803855f0daa0e7419283eb0f361924525479b89ea388437c8591267e1e6a1f5c6c707d51e6e3718ac68f0f2744803855f0daa1e1c32489ba8f0f1f3c27a86f90dc61e1c1918e210b224cfc4f747878dc626d44d7926f078a24023c2c76b140518860e286210ec327fc1ce8ad4840f081c51546218c4207143aa860d0ebb28e41ce8b128eab0054584839d145d18860e283ef160e07142b286210c9226ec39cc39d1495188633f83310e720c8c27a8c79104e20bc3ff85d307fe1d5436386208eab13d433f848d235632f4a1d8cb9112e31f422e82ab044b089450e473989ea26ec1ce832514a2166471041c5802a184c0e294190c2231ac3088015200e157c62b800d09ea14ec36a8b09153e30bc324926f0df2265c37183c51759071630881c48e5f1b1c3648acc891b1b7439241c5802a2c1c62b80150a76184c2468bf3179a1e1c0e2448d8c26005463580150e720054397848d0a761d5436e8c6c8eab20d43898c788e73) (ReplayFast.packedGroup 6 0xcc037cbbf0cdd00ce3398c07242630e42e38a17064a32fa011d3ff0daa001c1a3800906d2181c361851d0466090c39082910db6157c304860d000a0f1c19883c1160e109c21c80330292459c0af922b0eee017c259862900461c946ff8bc700b1008e5d180230d8e01ba02fc05f0a2101be03787e1177e206a011d213004501be3668b310ab9008e33985b5180e166c9cc8cde8013001c1a38005002a1b549ff8b0700de1b6c2af83c700120f040a68bdd001a38fc051812b092a05940ac816306fe007c1c984ff239a14740118841015e4d6405e82c909d23084299866f11f6285405b8c9c817b14cc33781ed12f902be5778ad7152a07a2051c6d500de001c1e380091c7e00345ee8347029a1b6c1e080150abe2c1c0028369084e28040af815d22ce4bbc05186291bfe09644ab897112fa1b8c3ed40a395de2b5c84b81e880134ffc00a86d50db6157c5838347000a0f0414885f5001204ac24a816502b2058c1bf8c55003e0e4c27f83cf03064f2c82493bb0a3a02f43568e0b014631744ce8a3503da02dc27b40a38d9a028c993869b0ca21bc442887d51399028e3cb84bb09d2028c6a284a50a721f543fc925718ad028e3378c2e80131b541a386db05220f0458393ff000a00541b48427140205440af815d22ce4bbc0048629021602bc41e83f7275e44da004c34706d21b54583800514024bbc36d83c1084e459c0ae815f02a2087400a85f505224ffc2af80a31d821af43cb8009186a28d45528bb318e21b1c18f864305a10026002834706d2109c8b38151002a1b3405783cf20b220f427493d700121994750870d131902be002834706d2109c0a88015071e439c8e4804f06c6308c55d85991319028e0028a0125de095436d855f265e14bc116804f0976199408584e90d321b344a08c23079e41649288ea1131901be0038035800a185200fc6b70839001e9ff8006802300440be8563053d00462b2856113ed001e0e283cb0eaa183436a86db038a1d5400387df0bde004429e92a0802307143aa80070f8a157c36a802f0fbe10841a882310bde00ac00d82c3002a0daca33814700220f0c0a686c30e92062c28e936900de193405285910afe028c25b90551fba1464472816901920bb432e91cd070a00d448c801f1221028e1a8823101460b8c06f82631fc5007e057801f024b01a446687d112bd02be27a85cb0ff21f5429b92e9091618f437c40a5a32e466a008c55f0daa108405780710d860f0c5dd851d014a00440be8125119a18f41034125896a28a2052c393072220748e6939705a605a2008c75d0abe05440ae815f0c9a10848b38bbb014a0044092801f8c7a007a092c5fd0fba02de13e824e814b12ac9eb4011977613d421080110c7a4ba429b87d50ff2172c2c8870b234e01644cf4011891a23341124007838a1f143aa8b070daa029428880070786401c71f855f0182108c1a9818b016e00447eb815f02ce059420e83930e5a182c19d8767083e0874238809f024a0a7c110876b0af21eac8418058824b048c1ce8931126a24f449784251041048e3bd8ce708b2016204fd0070abe144436a812300b2283c14f89f509e6280a02cc99504763a7a008c1c50f8a1d5458380a5000e02dc36a80c106a60f0c211818b200e157c71f851100224a9402c809f024a15e41758ea0824b0b946d7409f843a1444091809f13d227dc19f89c6813f37fc17381e880b31d5430381c50482087436a83530846062c803855f0a221f141b581e110760bf4549815d118e0eac19d80591b5e1cbc14f806904421dac430895d0f562b2a02cd2a5043a14440918059041227da02ccd01037e1f34507809f024a12240bb8d4921960162092d00b08ce0b7c0e48d4921ea432c688409f9c62377c0cd8eb280b3232c6884011838a1f143aa8b07014a001c05b86d501820d4c1e184230316401c2af8e3f0a22182c09381250d7e10740c080110c9a231c0ac805907da027c19b847d0d421edc4f8834f03d20a7a05bc6d501820d4c1e184230316401c40b8609016e3f5c0af804b02ce0b4c1c9872d071a13b414d833b079e16340f9864f073a24e20f9d0070abe144436a812303e608a411d8a0f03da0a7a11dc99510a6380a05bc8170daa0d4c1e184230316401c2af82c3024a02dc1c9872d071a05a419d83cf03c220ec3a182ed0d420a6c0f982290b12164411d820f053d08ee50785d1144d08a6114829f0656083a114ca0f0ba6289a0f9c7f90f220e9c4f740b7902e401c2af85110daa00541b5815d006a0144a3491510d420e043e791910b2202dc14f806913ea1a5c50140b7941e02dc201814f87fe3da205bcedb07fa3b9201acce3006a02da092d0070abe144436a8123166e0e7449a90831279048e3e789071212242c48c89110dc6191c37c40c1a7764e7c81940078daa1b6c0e283c30f8a1b540198007038a1d5458380c1083a182c12084390d0605a44028ffa81831f1436a80330abe001c0e28755160e0294288814f02be056406080930246049412082e105ce4d4421c81810192032c46a93af1b22113c9cd8bbb0af611f420f864d08e207cc6d7829f04420b5c706859915b507ce47188350f8e08a40f98a26845307a44fa4125838a1f143aa8b07014a001c060812322ce05640af815102921b54019855f0a22182c093872b002219cc5dd864d079e)) (q (ReplayFast.packedGroup 6 0x28c79e80991ed6091476e4099a00e0f040d980a302560114001831b013207840aa81a710ce39dc757890520e6101480c879d0e361d3407181a4813306cc80383c1014601141ac80031e7a3b9c1318ddb01c61c6c3c5809910ce0e7a04cd007014601146ed916723b202641618265a17244aa131d097152a3c3c161825986f22f82122c0ed05e605540d38e7721e63aba120c04504e108661e38330840b3cf413b8f6a8367011400181b304e23a4a0d9d0ad000606cc6a0828106ce3bfa0d9c27304f60d9c69741af9e7a09ec6b04053848228e2022d00707e60f04803938b00a6011403f8019008e54640b540ab93a20e644f0404580a6401c9c5860f061a07441fc830900fe011402482ed1b921ce410c4053a00e0fcc0018039061e0c2474980ab1b5a014c0d78019057106be80383f3078600e4187830900063a4c0558dad048a08640d98dc880a7014c1e18245035e0862029c053009a0bb413c40ab8056006c001803901b2401c1f9938b0c1e0ae436d86b90d6e1d9404381470a8a18241e18246810f0f141f94039a00e0fe493e81d102dd000e80380032716510c18983f9003601fc12c4003a56a098ca0890072562000c1ac83c101463c3c9d883c71dba08141e48d61120209d482e816104ca0da48e880d922c5000e95892b504c6504480388d900063d647b58f0f2762021c178821905da0f0c36d86b9249a09a41358f9d003600ac01781c70192036406e824102a6115c51c8f8d07961a6c2678fd7031602ac2568d611d5e1424127803901da3ac46dc400384c6401c051800304d109e66e4821880074ac495a826328220f141e182190036372400180a8843326ac1cc89ac840b00e47ac82051ed64ec410c94b284eb084c1b4827182c23b72131d2b504c60a0c14092b11e11098e131826904d6006c064807e84c7355413e92b11a5d09660038c3c84a7001c5a5839907362ba40028a128483194c51b40eb89ca1bf49dc405b80b611a4075905f0481093e46185b4849b15c47f64241807642d211dd00709ae400c9ea81f70c26077447a42398da6466c8988700846b0e644e542318b1a491c315422d83121002114c4ab1fda0b642889111087a506c914874a844b182421e42239e9e3df413c8d7c80d301a4459406580ca363a110c59920ee1dd2106c4d71119082e362853a841334fc6af8d0522aa3442103c5710b6907ce2c98794838b071456a800707322cd20e2c007038a2cd20f7c1df07a507161cd800513fd05060a0919e8377229c78b846b08be34aa0cdc1b10799064e23983be83070a2c2e14181899e492204fd24d013d05f6336861482ef22ac111415184160934002928c80e301c40dd414d8d620a72098c5090c461a6a092c0c9018e0fc2085c0e711d503561ba8ece81a730641ec8b3e81833dfc05fcce11ce61534737406980d202fc06082710262154467d40c19a56154467c40bf9df609fc13c8f50817b07440e99190814b0364052406980d2154472c80d519f902de6798e6a80cb234c03240afa15e0c24052c0c7066d028e4eb93b4813f40cc1d1919a8117037486b406f8d8a1b1c50a406da4d2114417a406982623c1202fc727249a40ca019cce300b2118467340239ace246200fd121235a1bfa00ac4d90cf50046318867c800f4ffc00883c9000e0f041a3800501a2033c06680c30122022c00b808f011a00546e7801f0dae401ca0c807f085a008ca35860d078e0cdc33b92210726056411c8ea119d221a2011c55f1b9e0344061808b002e023447091271152219445f81ed1bfe0b240958513094247bc46d401f800e0344066801103260d1c00280cf018648843824011a7fe001c00a80110c26183402f4011800e034401480150066017c22b86d528d6033c06680c3012202349108011200e034c8f7801f1b6e1cb42c6401f800e00a400b8b07087e34cc06180d10a3201fc0678337011600940468dcf028e15ec750809e8023001c00a803300be51ac583864d01a2033406180cf2442005c03f802711fe008c1e18889003e21d40088881103617ea011c00701a203342de80150066017ca3588ff0186033c9108b07002e01fc36a8091011600a4012808d07ee008c372939b03de05242c791dd079610fc36d8dcf028e01b202fc891073a21da019c611000e005447640238186034406780cd2442005c013887d003f0ccc12286a08013002418f903e801326e41918a32800f001c1e4800700120f1c1a380050daa18345838023200e0cc42af8033025605940ac816327fe04cc0a6820d084e007c1c984ff03164734060851d1c1602fc210854101ca4da4052859100be01a453a8c450cde2dec5e889f717960a8405b8cb10249017e02f85390fb21c4c03786e30dbe299c5dc8c79174d017e9098c3918560e9472b40339c7e401c2af83c70c1a00141988b070daa0d1c1e083690466090c304860701821c84361835308460e4c1c788c70e061474297841b27fe057c1f6863900be034c5cf84b3097a18a449481e900661b1c466881b104e028c4b1896b12ba359c44f40a399c6339c3b78f328067257c3f98058804700240038023160e04f4099818106ce001436a83470c1a0cc4099812b0782182c36d86c30a821d242af816502b2058c28e87ad072228f45dd8673079e00cc518866f142e301c61f8b9b152202dc11a40338662) (q (ReplayFast.packedGroup 6 0x94611d859904a20f7400381c509ea159407182210b9619443fc87e9204e2d5c3c38b6c84a309140dc824f89ea0712122c565038909062b285da8477071427a856503720f740038b40804b00ac012843721d508c636290e4845f3ecc2ab8e8a83430c9444f4095812a07ac0d0421f890e093c34f421789d216446434039807218da109c1ed1209083605e81fe81430284581420580660aba0f8c00711b107568f6822e837b0774a0f41bb87fe36520d9c6c7055506be01786f4835b1b8432d405780ae39720cec4d916e9064e00389e4830f15bc9ff85e50bbe18b47f988f500324b120c2c81f10a217e4a0141778c1a00320a6c3d7029905060bb814115a505de0038b33000a0e6c4fe4141800e4a4209fcb5d07b2318a094d057261d046e41280fd2435042632483ea8117022ca1240e581ca2b0c003810881cb00144f6800701c904261cc8b2081f715b40a040e587362c82071c653044102860198dbe813702ec3c99050812719842ca931080ab015426484d11f6d01567da84cb1f8501360c983cc807312dc17188ce806700cc1e183c10c26183412340338c1a0f040d980e50c26024c24181850e7a515c0198039126e0f8c0d74039830a515c46086bb0e4e0efa019c09b0366039404983c1030a120c23f83c3078a09043098039123a01342d486d32702037ca0c900715ae23bc20a81090b221cf42af820f0ff21f540068055006603e40828aef0d4210840bb896080ab3f5c03b844315dd00ce16484af110600ca026c3c30366039430980390782024c0c280070136164423f8241009a01542de80a10ad2179407181050751038e2b484371fb21adc3b240a1814228fc4f040a18dba48e41cd839910a222dc6e189ca80ab14249ea404d8eae28d4552821f161d00e6003809b0366039404983c1030a11fc12080390a122b5c349869906320fa42de4039809a026c0d980e501260f040c284830e7a11c41208613097600e486a83bf03260d5c025869521aa19440a986a111f2278c0d689de8073013425d81b301ca024c1e0818509061cf404d945708fe0f0c12086130d3644ec02a80a10192041407186fb075e1b0c01c854320523b5a071d2c7077d028606f93c91c2e4e0202ac69b0c260f0c02a938b2791015602684bb0d3644ec04d81b301ca024c1e0818509061cf41e28241077e064c1ab8055014204149d940a18d7612ec34d913b02a61b6c0b485d703fd013604d81b301ca024c1e0818509061cf41e184ad0142013408d869b01f6038c91a411ba1aa0efc1ab81528143024c25681b301ca0f040c284830e7a11fc120893707ce08141f2404d878606cc07283c520ba024c04d83c1030a013407d8a95025205a482e81ff0bae0ae2026c3c3036603941e2905d012612b404d83c1030a120c39e94570482184c34d90d50326028402681d502d207fc2eb8453037601a4a2c8df0813706cc072809308fe0f0c30980d90e8e42e404d867d0d35026e0d980e50c26024c1e0818509061cf40ef893728ae03641df86bb246e0d5435f83c3078a090485c81d30e8e16ac2c884e9095a12ac04d820b11b21b6c36e855f037a046c477810911f61c2452c411b833a046c35080aa813704fc8c5409383660904049809b0a1a03640c3823b041a162a04dc09315ae142412293d7076e0f0c0d986130126142456b824501364f5c1e286930d320ecc18c800704d2230400d85250042449c25c410983da23ba04dc6b927aa161a049c1b30c260f0c1e288cf0192085c04992b304ce084c1f386d7267a04241df4093878606cc07283c5078212dc46780f901f6085c34d85e109660144210905d0126184c11881f108aa1bdc1db86c30bce026a116c2fb1e4d026e04d8915132e0944493409b845a026c0f68a9904a2315a116ca371376274451786df0fd9085e1e181b301ca0f1410b41f18b0e491c27d40e5890e21ac23b80e50c6e08b40c3866903e22b5c47e4241802e479c365423b830e253c6c54217896e233c102c0fb275106ce30983b50366121c1029457078611fc047823b04820c1460f869907aa42e410b86d30ce216f2120c48708fe515c120869b09564c5a120cf5f0d861b4c398423b878a06cc243820528ae0f0c241824101b2031c2d582bb0036085c054801b088612ec36c823a848306cc243820528ae0f0c241847f04820c14188869b0a124f54122c6d32701090604782bb0036085c12086f70e61090606f8ad70d3603ec96b4205878206120dec4a5134e41ec4c741b387620ee42c685250a5606cc25b84b90a121414221801b037906ce1e183c507720ec40d980a9119e006c2848505037b1a4c2c686bd0d72162c6728701248a03642de41b38772163429286b9076a097a0d7c38704ad06962f586c10d760d3479f411187822ca2079c6cd0b32147c2b086dd0d8e4cdc47985db108a31447e581bd01e61f942628303021e1572022c3d7159100de02280031e7a00dc0d7820504e63ff4787403787920264022803702b6000c43380ff078224147eb91d10086006403f4037813201141e08d61079205b48b38359006e073c1e3936701c700640a940379c563abc08880371bb6474439b4099827201140019007078206cc0518f3d013235840b081570482219c73b89050266038c0c583c72171038e75791d921a60b747ac4099808a000c80383c10366) (ReplayFast.packedGroup 6 0x48c03b8094812f1ca41dd9190812b242c277891080ef0f1c1b4834d0d820f040028fd709d201dc247801d00fe031c8b181230736024e4a284ef129101de9ac946d07122e7c091807712fe03144664061868e057c1c9405fa00e001402f828702ca45ea02cc3c90c1a1b4c00280610126017c02c4093960e024a02cc3c100ea506400584e923a61834030842100b2001402d86a1142a22ac50c40618782016471f800700ea002c2748177000a001c02f8daf200e15b44ed81e902ba32ca02cc6d3003e14c430686d3000a01641e0809300ea016c02f86a127ee018202dc60d000a016a049c34706fe22f48bd40618c1a01641e0800b09d205dc002800700ea474c34d866b02fa001c29890eb087a108400280610126464404a85b3078e1dc40a982bd0886364c0288461012e015c1664097800a26ea04ad1910b22401c2af851f26ee402c29b81dd0faa06ec3fc8cf70b9a0f4407240938da614c400390eb058a5464159816880eb1a5481983090471016600584e9200e05dc002800700be1f3402c806119660dc40ae8e0f0782254c0f44059800a002c2748177000e017c306805880c300144f040599b5e1abc34a9033078e001412a951906ce148a005c007200e002c34990330c1a001402c806102b25464090802b003214a202cc60d00161a4c81990070ada466c0ef8451079244d402c800500be17542c8855f02ee01ac1e0886d02ca44047eb83c7040a0da48b18075012627c40378a2f08524dec12987d11219024e32784a512fe1b1c214898d108241ea03ac46f0ef61ebca01897e80c3183400586932066401c2b6919b03be11441e4913500b2001402f91210d3205dc375807500c2278404489a5092610945a6406187360df403084031e520dd473640898112353413d8f28811309dc25f407580161a4c8cd90072066077c22883c9226a05a4306856d00b2001402f91210d3205dc019823902860bbc1b386a113c201d4044840318a60dd468b845d1da10226044837519fa117473740899cfa34d203ac061080635347948e6d0caa3a9a030c0d518a501660029055078210f487587712a32220c0b4400b800a05dc803806100164484003805f0c1a1b4c375805900ea02240ee81bd02b2054c00c834d06d20f1c0e040898f9a001c33f8cb31a0227847308daf1ae6344434a91191b021d04267830101ad01d602c800502ee01840059121000e017c44a81d9196627846d7869520660c249184059a7ee401c2b6800502ee0184005800700be1b4c0af816702ca0f04044834d00b20f243944059a00e059400281671fae06d402c817700c2001c0af856d00be183425d8074811300147eb860d06d20f241e39129009212ec0e082110b02016403ac94d00ee482201ccf3b1e4a398c0bd8ea28017001c1e094190da605dc030919b0d2a001402f919105ea02f40eb860d200e38fc03a8daf02ca3f5c02c800b097600e403bc6e912fd01d671f919b0d2a01843068177000a00e40f4837d1fae12ea030c60d0da601848c883c1000e0bd405e81db00ea079c8bf843c80eb0014003805f00c2466c34a91910c1a401c369856d079201d4a3f83c1024901d6003807507820b140b44075800e00142a1816310962cdc03a807706ea278203bced308063cba03ace53080639c2030c0070c1a401c2b690eb258a401c30693f70ada10f41e48071092e43ac002800700be018402d800707821ca403a86952066077c8574075800a401c00389e100be183434d91d30cd605f407581bb00ee074c0b1820d0756038403a407799ee0ff476d407591f2082472887170e4601d41fe83711e5d01d66ec809d1ed101c621e800528fe01dc1e082110ee2110a030c005166e016e1e38d508073001c369919123361a547b984031dde07446ce400f8b321b3437586dd0b8219fc01c84970c8e13cc03880930cae196403086971f9620fc422850f207215941ef878f0ea61f240f5918500ea14440ca83a100b6025c0cc8ebf22ce3a3439990790ee6003c08a82a50759016e24b84a91bd6016c8b48d7e80eb125c0ca83a1237e235403a85bd09ba138404481990952108402d8407093a45a46b94089811202548b38ebb10fe3ad204ace8910fe3a0a044c55120f23ad4086818a80eb125c0ec81dd00ea391402e810f20f2068c0078115012e154a03ac195032e06640428df5054636a2030c039092e191c27980930cb2195c2e086cd0b3201c433f86eb01c616d48df8571012a07ac0f2806100ea16f466181d903ba0f7464c80851925018626e84e119ae334404480610816367a04ac6eb0b82038c2da85710072125c33f91bf0d3a191c27980930cb2195c366859900e2173c65187f90ff61fdc0fb874d0f861f8c7ed84dd09c246143c1879f19ae33441ef8061081611ec3dc87bf0f5241f439a844d012a1594839855c81c700e424b84f30b82166433f871e81271664366851a80e319fc37586170ca6314403891bf02fe3372038ccdf0a2e336a01cc0390c8a1b142cc8e04807300e4128814109ea159407181b907ba001c5b34039807209442cc807110a21e7c10f80f31892050461784f50aca024a079c0810d8a19140d680f3184d087e10f86c50c8a06b45838b56843f2c1c5b2407184a21b743f48231204e312201cc23b0cfe065437585c1090e01c435e869f043e235480184e50071))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4375826f000e15bc07d8079169e158c04c83c102e2298401b40799fb21aec0c3887b02c20da203ac00700f2001c03a839d157901d69fb8041800e0e74020808900ea2af2044c007008201e60008b708083001c5ae808900f203ec02080070c1a2d4c3108110811301e407d800716ca2d3c2b281e280f30e740038ab88083001c1ce804101f62ae2020c0410ac601042b28252808301e4000839d000e0104044825316aa2cec19286470b32395a044c67f073a0104288826f000e022459e84f5064a0f1c19880f107d50226323832528a24fec4134079873a001c1f08ab50ace010455981a10c8e10940d988268083022403c8007008203ec5808abd156e13d42cc83251b190106003804116c62d6c0cf82528083001c047809316aa01045b54093800e089c5a6862107822c8a047c007156a010455b4089800e02245a88ab8811301e40038b4f000e2ae45ae8b71078e13d43c08a5b105e3f4a03cc00700e901de78e835d1c79010627a8567008101d60008ab880e32bb40028a1680db112c3de406381ba1e32030cb01000228b202fc08f0122033c0688df680b72c4431f85b08097152c02585ae8093191c3258b6880733efca1d8fc6804b0094a0d403599b2176a011c9a3025e30ea00fcab7025e252a006cd071b06155c6ba400b8d8a17fa004c1fd0a1619c2000d3f7078e1b4c803800902ca007c1e0800b000a00041b480630c2a0d2ca3f804b0192031c0d287068003401c002800b06621b4c0048165003e0f047eb83c90002078404e80fb1ff6440402480570186032406380cb024a08e417a85b7235a01c400682550316189409187ef1ace053a00fc061050e45ea004c007000207843698009006a007c1a6813302d20da40de9116803f007c06e80db24624daa00fd0070da600d400f800900ee00040f0800b000a071401183c700720f04031812702b202549348779200500e600283c70662017c0f44023800a00041e4806d0072002403b800b0782008c9348bc52006054c03c4023806a18240028001079201b40e28077013a002c1ac8075078e008c27a8a268047008c7978d5302120964783402380b607b40114079824a06ea03ac005043101b63698035003e002403b800b000a01b4304809280db00141e383310d4201d402fc51124d2400c07e88430b6e18141af40098782002202cc91703da28a2004c009026604f48038159233646b48c880770792000404e855f0da603ec005800505ea02bc09280cd24d2075c02c83c706ce071404a909906fe454401888cf25523f8a02cc12b000a1b041a583650d42071401c8cb3084213b42c7805909ea07b4486890f0b0a206202cc25301ca3d4c4888a1f0fa605d4059403984262772004d1910002078436983c11b8a05a2000c3c9038a0274803855f0da603ec0058005000e01dc000803900b20f04031813d02c604cc02f859100f219448d684e5059214642888bc5240601b4064811b078e33143b882bd001200c42618fe280f3001c000803900b20f04803806302c6017c369800b20660494801801f059101661b386d3006a007c3038243046600e40008007001600141e08079058a016203cc3c1200e002c36981690592017c96291cf00da0d34390400980121804129808900b5017e00586d323360bd48d692690591016641d8499037e0ff470740398002401c0038077013a03ec005800502ce05940af805f0782018c7fd91010092030c06480c70196049411c8059235a01c41e38fd7234209540c5862502461fbc01c8eef1db609dc1be4071847246b400586d30c0e060c0d7870680c7002c00283690d7e182c30a4001800e401c36980fb00160014000816528fe012c1e080c9018e0bd40388609078e1c1c1b4834b03490006002800b04321084803800700ee02742af80fb000213d4129807907821a8407280630dc6147c32488cc80f31b4c07d860906c222f2031c005078e26da000c00500161b4c07d9007013a001c03b80010842157c0319269078e0f0402b82f50d42400c06482390ca201e44da89b70ba640ec8104079812e0c8c64f825a80c7348476d8ed3064600141ac80631d920f1c02b406386f252ca000d007000e01dc04e855f0da603ec005800502ce02f40ae8163107612641068a931b9e0bf41d583c1013e0bd43288001092e018c112825301ca0f1c35086c70dc6096c4db40018b2219441e09007000e0494070842100ee02742af807909ea30540db888f0ff61ff43d8871308de1a2472886490e2a0cbc39d80011bb248b46d440798da603ec00580050dfa315403b80c5078e015c1b480790c29031611286a11411027e80383c10da6027c11c409d800e027204fc00502ba058c213917a813b002c5b78005073628e201ac00b0069025e3638da31939017e1e0805e811310a40444095866206fc6d78cb314720c8c4d6409384321a8203bc0050782027a03acdaf0389017e0058005253602bc185903280b70c8c4db40598da61d42005c6d3000a05dc803860d001613a402c81671fae017c0308075009244a42b693f702ca031c02d8e3f07820bd41e383c90ebe070422a812301260e6c04a4075a00e016400286d300be01847eb8167001613a4306855f02ee0f0403a91d30ada4fdc1e481651c7e0da4360834d0d3619ac04b807700e210f42c48e1880ef00147eb84e90976) (ReplayFast.packedGroup 6 0x2de000800500a628ea04cc0070782000402383c90086045c07d856f027a05540fe8343078e057c2ec80bb14c2026405b860d088607ac21e40b7800e0f0400083f3000a0cc401b8a39016e04946d1415f8ade0d0c1e08043022e0554003800107e60014068c11500c902d61e483c1008604ac07d8005000e00041f98207006e018412d80b51846055417e826b1ccd02d60218005000e00041e083f3256a0f1c1328e6680c300141ac85930b3a0182021c3c901f6011c1e08007000200141b483c70d821aec1a68fd90086057c06881150169034685c80d11dad02d61e38001000a00dc05a8901138226d46cc89b6816b000410383690d761b6c2af86bf06761b041e3800707820fcc0028345016a059450e891b13ce07cc4f941658b2a3c447b682cf0806331c8fe415f8342043c26e81f72765010e8b3804302d102d6000800507820d141ac825301ca244403086c71ad6471c51481d91b1228242388127016901d60008005138206e44db4047800a01d400b8103225201fc02383690d763f6444b4075879203ec0028fd7000e00041e083f302be44a403f947f008e0f1c1b486bb0d7e12ec36d860b02ce01d4a3c90b9022a00dc1be821480eb00140af912900fe011c1b486bb0db6059c07d8fd928fe1afc3058fd70782001c00083f304c636c40b28037120e243448d891300ea24120c2c00700020f041f9800507ea36c40b2c0371221057e07f8001000a057c0c388d482bf057c07f80fb000e178c0b281850317094c0928098830b001c00083c107e6001412b416581fe057c2f180051fae001c00083c107e605ac8b38a6104b236c44c7415f81fe001406380c90782000436c81650ade2354130827106d20f1c143815f031e062c0c2911704a9057e000856f11aa0594003800502be03fc07d8fd707820fcc13342718ade0594003800502be03ec7eb800107820fcc3609163246e099e1318db104ce399c6cd8037121a244448d85572891099e0038005006e2412131c3c1000e0004002811484c3032c227425f86ea096e01b8007000200144f389dd0856276a034c0690015084e1f9821284b3401c12bc1150b8902467dd8fc701e635fa046c08d0121047e704832905d2047a0a0c6cd263e05047e5425181c63e5a121c245037109060cc81d6847703648234239a8b60822119c2bf11e108b61c481a0844f06642594225a44e15120e6c1cd0319084e08a82128443379c0718cf0843f087c67680eb1bc9087e0da80f319dd08461088eb501d6343a108c1b5042108663d380cd1f223e640da8f9c842717141f7421181e63442107c1f10b2a0fba048c0910341082610485de841b065c2ee42098922069208cc119031908162d684dd0a69080e09288f283d7233c00e840f290507a62c881d683cf4e2c307851883cb0e6458441e387322c520edc14f0a8d07660cc88e9034204cc015872883a316640e841d7829e04ca0e9c19903450746122820e838b11b40e241c188de07120dfc44b038906ee22c81c4836f13ac0e241b588be07120d9c4f9038906be22e81c4835b116c0e241a58ae216fa0c7c571031d043e2c4810e8347162c08741a18b1a043a0cfc47f021d0666243810e832f169c08741958b06043a0c4c189021d0616296810e83070c4c1fc4099800a02620bec037223d05ee01b8846822f00140c34003800e000a084c2f902f9039e00e8116812f00dc1cf406f8c8a131a036c00715ed012e37186a4806715ac21b401789d2415400380171fe6011c019854b09d2415400380170d3244040198fd70c1a00dc0e28a2f1376285c21485631bc100ce2af856d0ade00dc055804b038a183405580330782025a019c06f015619fc0f883ef0dba061437680a3060641ec2e5826102f61fe43fd84970066185c3f487e300da043a04fcf470aae1534732409793de28ec51389e107ba027a025ca3b0442289a00bc00701561a4c34c8ff322020e2c7eb801b002e0064023883707860f2c1e38183009602ac00383f31fae071482a860d09d200dc0f880a3030a14240c3837d02121764021815b1f123c3479b8f831bae039c7248203012d061604f83ee83070714274856f006e07c41f780a3013d02ae01b80070002184c0554181806e02aa0bfc6bd08f105f6178822c82f722dc1cc8a5882ef09040e2417187b206e20a7c525021d0506317810e826f102458041338b0e043a097d28b021d01b62ac806d0aed049e21281c4824b158c0e2412389de071204dc1c527ee15bc6438671170a129c04d40bb81760712090c1c5068602ea08dcc4d0389045e017802907f5045601b80a2822313c40e2410f821e2be41cc800716ad043e0028037144104362f9802b0036071c33a83cc821310f41be8f6481fb11940e240f388c60712078c469038903ae23581c4803f007c5a640e388c20712070c1df07f1035e21481c481ab1a0c44140d1820a07fa066cc691b2e31aa03cc0791601031608b841881871d3c40d40bd914a2262059c1d1270902be09b83fd07fe3b6204fc5650371004618892eb0021027656081a113890206040810e812f02040c0409581020b2a049c081170d023e72d867309b20b642ba4089865a10cc2a34079838a420c6e8407587ba0d0436286cf0a3e16643798561030a143a020c00117dd00de1cd8037000e2cd201bc007006e0e7455c40378082)) (q (ReplayFast.packedGroup 6 0x3c04e401780c21bac2b4806f002e01cc02d8e5b274219cc223831709ca155428a80cf0bca026c3a186150c12133421d82ed1bda013202dd1210b22016c034876880e7018400b80e70c2901a630a946b072e05fc5d781c7056e0f3202dc06927fe15a430a80e700b620cc1a4946b038e0222034c4a7030d016e366805b1f823614071806880b71b3402d8d79036a01a628d8b1280b703c407980eb1f7a3e9c28d83210116457c51c826b1df5005e03086eb00de44842c893ff0ad2183402d809b0a8a176400b851d0d7a053c0de8d87041208e434c869301b2045c319826b162201a410e824707864d4c3d3406980d20f647f38ab280b71834030806f0ad21084439941b00ea17945c281fd00e6076c0a78197244e0cf406f8413045a4f441e1803700b61b743d089ce80e701842b480750bca129c5c2860d28364444375806f224207340d280dd09ca137403980930c6e24ec16d850681272c441608ac702ea08447528ebd0c3e3b0a039c3c300e501d6030806f0bb2061a037c5690bba3a6c03781db029e075c2a2833d0c1a0b62037d3ff0ad2177c25385970cce17748ce854511361084126806f0c1a1a4c34c80b922222c4412582690d4222ac4e7406f8dd6185430d832101161824307826b0d42167473389c280c301842b493ff0c2618447ec86b90a8a4fcc19e806e80e32b840888b1280df127c3668ab916120f643628fcb263e07a2030c56d0c26001c03c85110dd62c0436e8599048a06e42e58cd90ff2298440d83c3069100d62b68b010a2201e41228034809301240568b3e80bb08d44ed4059806e2d3c1cc80708097012c02c80370002272a025c059000e012a02cc007000a015e5a7839915d9013e0da844480970e6401b89da8087035c03740419aee35c42b98d0e807b191406b8172804314840eb4019849e044450440039a060dcc6ae4001800e010407d8003112a052401b8263008e016400c80db039e113c08b8159008600041e48061009e0bac01040018032036c2278059008e098c0008d5b1f0a038c7c140018002011c131801901b6113c002800300b2045c0ac8043047e073c0ee80d901f622540a4803700ae017485583c900c1000602382630032036c22780050006016408b81590086073c0ee80d901f622541e0803700ae000485c91a1007a0174306879b147219ec05b804b035e3e4202ec44f000a185402e837c8033016402380fb000622541e08149006e098c02b8001000a054c895941f00560064016804308a60f1c1e48249022e18340ae8061016202a401080c90196235472d84b3200a4af4303863480c3098c02b8001000a36c40c2891b2892243202cc0fb000601640a9912b21d618240214059a70e001407d8003112a00dc131805701b2031c06d81dd00b2183421e80611d220172030c0fb087a015c00284ab078e068c6a880b480bb011c000869b0cfa074c0308d6304a23e3a02cc003039e036c06c80fb006e098c02b8001000a28e493480a50cf63c0c30a86090792010c095815902ca062a01ec263042900ee01581528007015c002803d00b2000c01d8163008622c41e482fc809735946a586851abd00ee0028037007a011c1e0804b04c6015c00081691a3604e41358e4d01b20374177823b060e0c540a18ee91daa3bac0e180ed09a2155c0498ee3007616e47704059807a0f04025826300ae000402c80c901b208ec1e481ff1dd2153c7264059800a09aa025c1e102de07840008005006e0d1402b80fb04c6011c0b4812b0272059412d8a2d04a61b4407286c70a3e14e410183410fa63f6c3c7870f029a0e9c30c8058807b03ec131805700ba397c6478c91007a0784025804702d204ac12d86d106da063a025c03d03c205ba01ec05d04c6393472f8005006e03ec02b800107920f041e38a9305fa40bc0fb8e6b1cf201840258df3007a28b412989110b4616840968095008e33fa025c163034e1b6c35c810e807b011c02e82631be6393402b83c905fa00141e3902f1cd60f046478e5f006e00041ac816d19fe157c84d812100861c5480283950eda39a46d2877d007a4234163804b0c820cba02ec057000a00dc131800100ba025c1e4815f07820f1c0a5812110ce0dd467b816702c62a4c17e902f1a6e04f402191bd1b4240141ca8e6701da49fc7918dcb03921c7438c8109058e1dfc0858075036e0c9a0a5c097078e057c1e48005006e098c02b800113ba28b44db814b10ce0dd467b816702c62a4c17e902f1a6e010c8de8da1072a399c18e8dcb0b4205ea04bc00501f6098c02b800106b2078404b837506ee0dbc6578cad031e05be2af804702dd063e0f08057000a00dc07d826300020f040238169025604e40b28a2d01ca094c28f85390fa63f6c3c7870f18260e9c0a6861d00b10596002816505aa07b44864165800200140f6891a812f00dc4ee89e7012e276c3c4876105a9057e1e48005006e03ec131805702be33dc0028057006e03ec0af8001152607dc2a78e6682bf27742b089da827b03ec12f8e1c8243200c4f3409996ba16645b8405784c6001c04c80010ade0f0402383f300ae18241a18117822e04846ae80f11f1904860d681af1ac1045e7c38d5b01e63e0a02bc0470ade001c00083c107e600dc07d8099000a185408b83c70a12015c0904117887a0df47c38d5b01e603ac7c1943b1f09) (q (ReplayFast.packedGroup 6 0x6c308807f006d011e6af8f8b01e63e5201bc3f3001200dc07581b5022a357201bc3f3006e028c021cd6101c63e3201dc005003602ec03f8ffb0c220a3c014850107e6013a014c0bb0012184c14b80470ce600640148a8f00d900a633981b51f4e049460340198ce606ec07e80451f8100460e6820c800b00640658043020203240818613208a09ac055860d01ee011c00280c70db61ae435d86b7005219c42a285bd222245c434d80110436091c1e182128053010c00c80cb0206001401580c7208a054c0b580ab271600bc22b860d0d4e019c0274019800e031c00280290032019c01d816a80cf00ac021801b008e2622014d0070051017e092824504a500a606380c907e200640218103019600bc01486110d4e115c027ca61009e3e347ca81bb1f0d013e0278f8b035a3e12027c0fd036a3e0a014c043003600640818047000a032c063802f0056115c0a9816b028e05e42de80288033010c07b8103009e4f0c00285e5008e01f40048079006e00640c94029a00e03249d786e504b200a2027c04300fa1852021c007018e4aac002c02f0196115c0fe810701fe02ec02192050c1a18240028007000203fc0838105019209ac35080091472093c1f74043820e03fc05d80430c1222bc0fe860d020e03fc05d9007000a032c06481f700ba013c0ed812f03ae069c55882b70f350176048805d1aee06d46c1405d81d6038c7df404f8002083a021c10701fe02ec803800501f2041406580c9005e00ac00d8615088245c434d867d0c620664021919e8093164c2ce80168087031c06581a5019205540d886db031a1aec36a83f9077e0342005c043009e22ca002c049283200bc065804908ae01740fe8005020e184c822938b018e198c06581f70012017c1278b6f00ca0f641cc800a80bf04fc032405d81f204140158027005e032c22b80ff020e02ec3088613208a017411b938b1cb6108400280c9078a1b6c35b863518de2eec3d0821880bb03fc0828fcf0d1d012608380ff019600bc308920508ae02ea021c223088a03cc449402987e60fd4032401d963e035c3d3401387b22ae2004c043009600241cc8001003a0f64037801304862c0200ec0090732017c0008b148013017c0038b710086012c00480070ada184c3088029003a1af435b85471fb217243da805c805300a48eb8066803b002430880070d9a15b4309805f000201cc0248067005e007429385af0a8a0cf455c86c90112321c0eb805d0b3a17c431940898dba001c2c885351f9631441fe8bc90125019e00486110ada019c7ec86b91175019e2b680090c220224007805f040e16740334089829e08940ed406780123f1c7dd80f3035a35fc0338faa80e700242b680070c26017c044809500ba01cc045405d8012001c309805f0002025c04c856d000e017204bc6cd0b222ae43648c51179205dc5af40958ada10dc00486cd0c261b74003800102f2321c2c88ab90d9231447e5865117920ff40868093a3562dca044c0090c2215b4309805f000e1ed40458089190e2e1410281a48117066429a82408113001c2b6805f00e7081c2ce805d9f8e09145ae4009800200dc02f81f1008601749b88009073201ca004c009120501d65ae8099048a1742037c0091271010e037803700020e644e8806f073200043098b1300ea184402140758002017c0f1806f80de01ce01b800713c101be308806f00be001c5b88043824a0004021806080df00dc00389e10c262dba02fc007000202ac02f806da5b62c4a02fc037000e017c30889e10002017c30880370732274202ec037000e017202fd4190096401c000855f00be147c030806981ae191408e4061800e07945b2405fa7ee001c026cb0107322d72022c0cd01ae301a005c00b127d008606d80cb01ba135c0104035800207c200bc00100da2c02007d387082d002ea0c8b150013003c00b800b0ad214245c28b430b2223c42a486cd1c1218340048437006a1a6c32882330dde2c444288131161100d62848e090d2a047c08688cf01420f32005cb13006a003c00b8569001607540268fd90d720234022404d8dba2abc8c0885110aa05d41188713158a1e642f440458ad23f6435c854503aa4114366805b0b220114373804d162d016e2b485dd0452075a022c569086e3f6435c854508424fcc00481d50dde146c428885509d2201c38985e5190e2e143cc868b02c2065c06f831b04ba0a6410e822b0c06292201ac653006a2c42005c0170ad2003c375800b0ca2194c588805f021a10da005d3ff0d9a15a402286e7001610d4a27809b029e13a49c8400b8dce1b140058ab7064a04a2022c6cd0dd615a40228b1100be10dc08685f3033a15d423881991542429c557404d96122ae432283d90281011631e86dd1046085c6284035802e003c375805f0ca204340194017801e1b7458080170d9a1664122861303da07443e587f90fee0f5c3f48fdb0eea19443b480350fe201145868ac91c36197a022c6dd22662c2201ac4710aee066200bc03713a1003e0308017001e183401a86cd160209142cc860d0dba011492885cb0ff21fdc1e18fdb009a51d43d2404d826e2b0201acb01006a01160918037139100d658082450b321b742e587f9006a05dc2d282a6806b00dc005400f802e2c0403086cd00f2166412292510b961ff4389800f07860d2401a400f808a) (ReplayFast.packedGroup 6 0x6c05d81170a06034a006c1f9001600048038003006e1b6c35b86bb000a183c06d80dd1f0e00340ad889502a6006c01580bb14c213642698633192900360b6829707fa3dd2005c0010c22000c005815502c21b6c35d86b9200e001430780db0c2607e400d80bb022e3f742698a6102660464006400ba1d607e4a404003800a184c803800f000e183c0fd800325761ae42a3854502c2004c53080431fba0192001c00703f6401c002860f0016000c01081db02da081c14788670a9a399a010c13b1525004e00281fb02da036c30892bb0d76009409d800d00220634010400da00e001430780dd0c22184c1df83c31f9e00bc0c8400b801e001480380070c1e07ec006800b02c2151c0ed86b925762a4c1038065078a2982006c00703f6401c002860f0006003c30886130002038c0048fdd00ca01845b7801316e1002e00381fb0006184c0058d07036a00247ee854d1a11002e00381fb0006003c309800b00123f742a8800c8017001c0fd9007000a183c001800f097a184430984e9036a02ec0218b6f16e205b4012824f03660f6c09d813f010a00446894003801e001425e80cb0c22401c000800b004e13a40758003000e183c0fd803b257607e40ce86b90a8e151444d802502c200440218d031af20844181808501d203d410f912f1a9d000e005802701d6003c002900706d6183c0fd8d93051e000a013c00b001e001406e86110c26401c00080091fba009c1b5860f03f6364c147826d000603c4032803b06e6140c8888e7a804f001400486131fba003c80380070c1e07ec032800703f6001400480210c263f740079007004e2ddc2ce83fd07ae030459483c317b1009e002800900421b8430890070002009c030801387fa1914000800703c2401c348802925761ae42a2842114c20f0c009897314b500a641787ff00e9009e0038b6b0d8a009a005c00f000a036c3088613200e334c66a80070c1e07ec7c68029001600247ee84d91f7e3f043768b6b16ee009e1fe92fc8017401c0078007000a07ec3078f8d097a002c0fc813b02da076c14b828f040e00b2005c4e9200e001c06d81fb00523a143078f8d097a2a4c7ec819d0d723f049f9830302c204d46ba801101de021475b40058c22184c13790070002001c01a800b001e07ec00281f903ea3f6463986b90d761adc9f9854502c204d4013805b011a44d406f800900723a140148d7501de00cc0ca873f1d6e504c1104033801e023406f93f3026a1514137822d1f660e8401f80330786097415892770eca3d2c7b08221052627547bc403f8a8a003c8b9822109362d0201cc2ef011a151402d93f302c207d40fc81fb01c613040df8d07007206546bd803f22e601c4678849b07322d0201fc2ef04de125c0198475040209743dc88d11a8100e60b08d13034205f439f833d033200fc6a0402782c207ec007826f034a0634643861b09d208a42588575004e00fc01c809f00822d6474740418aae15cc7234039807215cc75b40058016003c01a80070c26401c000930903ee00240208fbf0092053c09781d7206e051400292ca808307ec00780e3004600340b0829503b6012403b40299d0a0dcc1ba8f8d03063d2a005c035000e1844309800100c2015c06b800b261200247a987d90fae202c0118399055219145b740239602093c589400b8002401c3098611000e015c03080d7006a008c22781f903ea3f6463986b900820024005804702c20a5402591d70bba037c0d28028809710f40388e3306ba3c52023c00102da035405d402980f6011c1138028808f035c01286a709da06841c483c3056a1d3c11e8112808307e400086130c22001c02b851f00c2035c01a84e91fba49943d781c100d605b434188831cfe3eb42ab81c48047113c0ad8155039e507c44a8153004a02ec9848fdd03f2043c0208e331f5a16740118b148083015c06b8060806b001c0008035039e049401d866700ad00d60038613200e000401a800901d606d4092844f00ae00ec0fc81f51fb231cc64386b90d6e06949f9808d02c2037c0238b6f01be011c1778d03190e04440db81b3010a343c0a1819500822d1c1e188ce808f340c0018375062634ea020cd0300de037c1778399010a2d046878437028609741e1876514b60a4ca38403b848a013201ac0350c264c247ec86b70d761ae422781f503f2041c87b8fdd000e18448038001024a015c9f981350a8a10bc44d805b02c208a4258818d011e01542ba8041007e00ec0598293081a0efc0328d93043602f45eb403f85123f3c146818305da408c0cd403b8c2209bc14c80bf005e03b417b803b0b3e153c0418da680773ae474390f31e9900d630993091fb21ae40038001006a05849f98037824a015a01ac0f30c263f742a685511a1100be16f8034801700bc22b800a806b06ac0a8402d90ce3efc7a58e851ef238dc0e582ff01ea0202013c22f1f89006e822800108a600b434182b880170014017802b004e006c01d9205254217dc3068611092e00dc2398047078a182401a85e507864d9c19885dd119e002c93587271d2a408a01ac01b007648149508037000a0f0c91a86110c1a0cc41e083c5008e01fc24b85f7001609ac17e80c48017001400d807f040214040058673006a014c3b18f81007e3c7a023c125009500de01b803a8087011c02180eb036a357201bd205000a)))) (q (q (ReplayFast.packedGroup 4 0x93c5b74003800e001406e8613200e003c21080030ce6005433c80110011000e0078421000a002c54990070c1e000c30886130026135400c8045078a005c00e81ad1f21006628884d3014e0f143464017808a0f1400e8f9c8027003c00290070006184430980090022464c20a848100310046001800b001e004c3088613000201e400889208027049c09182528023035c9b1400f800a002c54980030c26401c30780dd0c220004007801109d2004c0268123049e007c00b84db09c613849128f551ff24814755909d04da3b3200bc00500162a4c000861300221844001900700260134091824f003e13a4007860f01ba078400b86510ce6137c2238679244a12dc02881a903461b3414240178dba082c00b859109ba173400d87f8803f01e41cc8b448037489406183c500c5005e2738f55087a103c353819f0b2a0172009c017049e2c6c1cc8b768023003c005800303c2000402685d30ff21f547a98056801f000c006c001006d002e36d86bb200e0014307800301b603743088001006e002c0fc800d004a481421e8153057209b4281807b0d4e219c2ee801109da13949409245192a29847808b6c801b07e40058001200e1844001803700ae0014307800d01ae049c0078297051e056c433801f1c4e0ff4715400fa00e001430780030c22) (ReplayFast.packedGroup 3 0x7bc31a874f010e4564000803700ae372428f823d124e29cc52540118c26401c006938b000a002430781e70db61ae430883f3000608e400785df01c20c4c06781df0d6e50ec5be81a10312002c880876500f600c2007c22907660682006c0050012002c081943b0006003c0578edd0c2600448018fd90d7200342a381570026154462383fd1c95004ea1d80af0aa2311c726400d8006003c0068edc8023001400480032876003c0578edd002215442a68c471ca9004630980050012000c2ef92690cc6017a007c2970017001400480030c26002c93492aa8017000c31d4005800e13a4001861300021794011839916ba)) (q (ReplayFast.packedGroup 2 0x2dbc5b28b5d0ada002c5a74013800600045808b13161215b401e8aec802300040f18b70801f189c7a9400d96c22d6c322811a8017147c03440098ade000e0038003000b00040c04003800e002c0028009200e00349c5860f2202000c30981e70bbe0044a3186db0d7218441f98239001e15141e1910b0d6e) (q (ReplayFast.packedGroup 1 0x3e001855f001e31ac5b2824f02e1003e001855f0002035c007824f25b6008a009c6130009004602c856d0005002e0048003002202ac00983990abe) (ReplayFast.packedGroup 0 0x380050c22002400580130022000c000855f001e2c0436e83990019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32133 : (runProg 6 (evenMask 217) (s32133,get4 s32133 0) p32133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 33] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h43 h46 h51 h64 h76 h94 h96 h100 h115 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u107 := (R u43 Z2189 43)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s32133 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5134 u100 100),Z811,Z811⟩,⟨(R u32 Z1614 32),Z5710,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2585,Z7061,Z2585,Z2585⟩⟩,⟨⟨Z194,Z4188,Z194,Z194⟩,⟨(R u28 Z984 28),(R (R Z5263 u51 51) u115 115),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1900,Z5999,Z1900,Z1900⟩,⟨Z2881,Z7269,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z366 71),Z4904,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R (R Z5398 u51 51) u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,Z6756,Z2055,Z2055⟩,⟨(R (R Z3259 u125 125) u128 128),Z7498,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z629,Z5018,Z629,Z629⟩,⟨Z1379,(R (R (R Z5527 u51 51) u100 100) u115 115),Z1379,Z1379⟩,⟨Z2334,Z6877,Z2334,Z2334⟩,⟨Z3564,Z7729,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,(R (R Z5167 u51 51) u115 115),Z877,Z877⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨Z2738,Z7113,Z2738,Z2738⟩⟩,⟨⟨Z286,(R (R Z4352 u51 51) u115 115),Z286,Z286⟩,⟨Z1032,Z5299,Z1032,Z1032⟩,⟨(R Z1945 u46 46),Z6319,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2938 57),Z7323,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4926,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1196 32),Z5424,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2089 57),Z6788,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,Z7567,Z3372,Z3372⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5048 u51 51) u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1447,Z5563,Z1447,Z1447⟩,⟨(R u43 Z2418 43),Z6898,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3619,Z7798,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z5196 u100 100),Z909,Z909⟩,⟨(R Z1761 u100 100),Z5787,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 Z2780 62),Z7177,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4494 u51 51) u100 100) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1075,Z5329,Z1075,Z1075⟩,⟨(R u7 Z1984 7),Z6569,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z7392,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4952,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1248 57),(R (R Z5459 u51 51) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z6814,Z2171,Z2171⟩,⟨Z3428,Z7604,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z5072,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R (R Z5658 u51 51) u100 100) u115 115),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2454,Z6937,Z2454,Z2454⟩,⟨Z3671,Z7829,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4075 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,Z5221,Z948,Z948⟩,⟨Z1825,(R (R Z5844 u51 51) u115 115),Z1825,Z1825⟩,⟨(R Z2850 u51 51),Z7220,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨Z334,Z4652,Z334,Z334⟩,⟨Z1108,(R (R Z5368 u51 51) u115 115),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7453,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4994 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u94 Z1319 94),Z5491,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u43 Z2243 43),Z6852,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3498,Z7669,Z3498,Z3498⟩⟩,⟨⟨Z758,(R (R Z5097 u51 51) u115 115),Z758,Z758⟩,⟨Z1579,(R Z5686 u100 100),Z1579,Z1579⟩,⟨(R (R Z2504 u110 110) u128 128),Z7012,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z5141,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z5714,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),Z7070,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 Z1000 116),Z5271,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1911,Z6067,Z1911,Z1911⟩,⟨(R (R Z2899 u52 52) u64 64),Z7278,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4909 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R (R Z5403 u51 51) u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2070,Z6761,Z2070,Z2070⟩,⟨Z3318,Z7518,Z3318,Z3318⟩⟩,⟨⟨Z644,Z5032,Z644,Z644⟩,⟨Z1386,Z5534,Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u125 125),Z6885,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3581,Z7775,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,Z5174,Z887,Z887⟩,⟨Z1726,Z5768,Z1726,Z1726⟩,⟨Z2744,Z7127,Z2744,Z2744⟩⟩,⟨⟨Z294,Z4400,Z294,Z294⟩,⟨Z1049,(R (R Z5304 u51 51) u115 115),Z1049,Z1049⟩,⟨(R Z1950 u46 46),Z6375,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2942 57),Z7346,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z436,Z4933,Z436,Z436⟩,⟨Z1212,Z5428,Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z6798,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z7580,Z3378,Z3378⟩⟩,⟨⟨Z680,Z5055,Z680,Z680⟩,⟨(R Z1470 u30 30),Z5569,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2430,Z6912,Z2430,Z2430⟩,⟨Z3645,Z7808,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z913,Z5202,Z913,Z913⟩,⟨Z1765,(R (R Z5823 u51 51) u115 115),Z1765,Z1765⟩,⟨(R u62 Z2787 62),Z7185,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4503 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5337,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6597,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7406,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z493,Z4959,Z493,Z493⟩,⟨(R u121 Z1268 121),Z5465,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6824,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3447,Z7613,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),Z5077,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5664 u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2472,Z6955,Z2472,Z2472⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4108,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u115 115),Z5234,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1833,(R (R Z5853 u51 51) u115 115),Z1833,Z1833⟩,⟨Z2855,Z7229,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4674 u51 51) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1116 94),Z5375,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2030,Z6719,Z2030,Z2030⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7458,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4998 u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5496,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u124 Z2280 124),Z6858,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3505,Z7700,Z3505,Z3505⟩⟩,⟨⟨(R u32 Z772 32),(R Z5103 u100 100),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1594,(R Z5690 u100 100),Z1594,Z1594⟩,⟨(R u57 Z2512 57),Z7027,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5149,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5737,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z7075,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4292,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1008,Z5276,Z1008,Z1008⟩,⟨Z1921,Z6199,Z1921,Z1921⟩,⟨(R (R Z2904 u52 52) u64 64),Z7293,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4914,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R (R Z5408 u51 51) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u100 100),Z6774,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3326,Z7536,Z3326,Z3326⟩⟩,⟨⟨Z650,Z5038,Z650,Z650⟩,⟨(R Z1390 u92 92),Z5544,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,⟨Z3591,Z7781,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,Z5179,Z897,Z897⟩,⟨Z1744,Z5775,Z1744,Z1744⟩,⟨Z2761,Z7147,Z2761,Z2761⟩⟩,⟨⟨Z298,(R Z4470 u100 100),Z298,Z298⟩,⟨Z1060,Z5311,Z1060,Z1060⟩,⟨Z1963,Z6449,Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z7367,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4942,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1230 u96 96),(R Z5447 u100 100),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2136,Z6803,Z2136,Z2136⟩,⟨Z3386,Z7584,Z3386,Z3386⟩⟩,⟨⟨(R u94 Z690 94),(R Z5061 u100 100),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u94 Z1475 94),Z5574,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2441,Z6923,Z2441,Z2441⟩,⟨Z3654,Z7818,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z5207,Z917,Z917⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5831 u51 51) u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2825,Z7195,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4566,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1098 u30 30),(R Z5356 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),Z6633,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7416,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4963,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1276 121),Z5469,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2198 43),Z6833,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3455,Z7624,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5083 u51 51) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 Z1554 32),(R Z5668 u100 100),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2479 u64 64),Z6978,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3696⟩⟩,⟨⟨⟨Z164,(R Z4142 u100 100),Z164,Z164⟩,⟨Z971,(R Z5251 u100 100),Z971,Z971⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨Z2866,Z7243,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4695 u51 51) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5379,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z6727,Z2042,Z2042⟩,⟨(R Z3233 u64 64),Z7469,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5006,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1346 28),(R (R Z5502 u51 51) u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2295,Z6863,Z2295,Z2295⟩,⟨Z3521,Z7705,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z785 76),Z5111,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1600 u96 96),(R Z5695 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2550 121),Z7039,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5153,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5742,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2726,Z7091,Z2726,Z2726⟩⟩,⟨⟨Z268,Z4316,Z268,Z268⟩,⟨(R Z1017 u92 92),(R (R Z5293 u51 51) u115 115),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1925,Z6273,Z1925,Z1925⟩,⟨(R u116 Z2923 116),Z7298,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4918,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,Z5414,Z1177,Z1177⟩,⟨(R Z2081 u100 100),Z6782,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3353,Z7548,Z3353,Z3353⟩⟩,⟨⟨Z654,Z5043,Z654,Z654⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5548,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u43 Z2407 43),Z6894,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3610,Z7790,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,(R (R Z5184 u51 51) u115 115),Z904,Z904⟩,⟨Z1757,(R (R Z5780 u51 51) u115 115),Z1757,Z1757⟩,⟨(R (R Z2770 u118 118) u125 125),Z7158,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4487 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R (R Z5322 u51 51) u115 115),Z1070,Z1070⟩,⟨(R (R Z1975 u110 110) u118 118),Z6507,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z7380,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4947 u51 51) u115 115),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1234 u96 96),(R Z5453 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2159 u46 46),Z6810,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3415,Z7598,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),Z5067,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1481 94),Z5581,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2450 u107 107),Z6932,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3665,Z7823,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,(R Z3927 u100 100),Z87,Z87⟩,⟨(R Z942 u51 51),Z5216,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1819,Z5839,Z1819,Z1819⟩,⟨Z2834,Z7204,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z330 71),Z4626,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R Z5360 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z6673,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7437,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u76 Z576 76),Z4976,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1288,Z5484,Z1288,Z1288⟩,⟨(R u43 Z2210 43),Z6838,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3488,Z7656,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z746 71),(R Z5090 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 Z1560 32),(R Z5681 u100 100),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2489,Z7004,Z2489,Z2489⟩,Z3712⟩⟩,⟨⟨⟨Z179,(R (R Z4170 u51 51) u115 115),Z179,Z179⟩,⟨Z976,(R Z5255 u100 100),Z976,Z976⟩,⟨Z1895,Z5870,Z1895,Z1895⟩,⟨Z2875,Z7262,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4706 u51 51) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R Z5392 u51 51) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2049,Z6750,Z2049,Z2049⟩,⟨Z3255,Z7492,Z3255,Z3255⟩⟩,⟨⟨Z618,Z5013,Z618,Z618⟩,⟨Z1352,(R Z5521 u100 100),Z1352,Z1352⟩,⟨(R Z2318 u46 46),Z6868,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3531,Z7714,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z797 76),(R Z5130 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1604 u96 96),(R (R (R Z5701 u51 51) u100 100) u115 115),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2566,Z7055,Z2566,Z2566⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5135 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5711,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2586 u52 52),Z7063,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4208 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z987 28),Z5264,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1902,Z6029,Z1902,Z1902⟩,⟨Z2882,Z7273,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z367 71),Z4905,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5399,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z6757,Z2058,Z2058⟩,⟨(R (R Z3260 u125 125) u128 128),Z7508,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z632,Z5020,Z632,Z632⟩,⟨Z1381,(R Z5529 u100 100),Z1381,Z1381⟩,⟨Z2336,Z6878,Z2336,Z2336⟩,⟨Z3566,Z7769,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,Z5171,Z879,Z879⟩,⟨Z1720,Z5751,Z1720,Z1720⟩,⟨Z2740,Z7117,Z2740,Z2740⟩⟩,⟨⟨Z289,Z4366,Z289,Z289⟩,⟨Z1044,Z5300,Z1044,Z1044⟩,⟨(R Z1946 u46 46),Z6329,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2939 57),Z7327,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4927,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1197 32),Z5425,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6793,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3373,Z7569,Z3373,Z3373⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5050 u51 51) u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1461,Z5565,Z1461,Z1461⟩,⟨(R u43 Z2420 43),Z6900,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3620,Z7799,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,Z5197,Z910,Z910⟩,⟨(R Z1762 u100 100),Z5817,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2781 62),Z7179,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4495 u51 51) u100 100) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5333,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z6581,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7394,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z485,(R Z4954 u100 100),Z485,Z485⟩,⟨(R u57 Z1253 57),Z5460,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2177,Z6815,Z2177,Z2177⟩,⟨Z3443,Z7605,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z5073,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5659 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2459,Z6938,Z2459,Z2459⟩,⟨Z3672,Z7831,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4076 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,(R Z5223 u100 100),Z954,Z954⟩,⟨Z1827,(R (R Z5846 u51 51) u115 115),Z1827,Z1827⟩,⟨(R Z2851 u51 51),Z7222,(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4654 u51 51) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1110 94),Z5369,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2022 71),Z6715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7454,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4995 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u94 Z1320 94),Z5493,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u43 Z2244 43),Z6853,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3500,Z7672,Z3500,Z3500⟩⟩,⟨⟨(R u32 Z761 32),Z5098,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1590,(R Z5687 u100 100),Z1590,Z1590⟩,⟨(R Z2505 u128 128),Z7015,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5142,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5725,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7071,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4244,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1002,(R (R Z5272 u51 51) u115 115),Z1002,Z1002⟩,⟨Z1914,Z6071,Z1914,Z1914⟩,⟨(R (R Z2900 u52 52) u64 64),Z7279,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z386,Z4910,Z386,Z386⟩,⟨(R u71 Z1165 71),Z5404,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6764,Z2071,Z2071⟩,⟨Z3319,Z7519,Z3319,Z3319⟩⟩,⟨⟨Z646,Z5033,Z646,Z646⟩,⟨Z1387,Z5536,Z1387,Z1387⟩,⟨(R (R Z2345 u110 110) u125 125),Z6886,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3585,Z7777,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z891,Z5175,Z891,Z891⟩,⟨Z1729,(R (R Z5769 u51 51) u115 115),Z1729,Z1729⟩,⟨Z2745,Z7141,Z2745,Z2745⟩⟩,⟨⟨Z295,(R (R Z4403 u51 51) u115 115),Z295,Z295⟩,⟨Z1053,(R (R Z5306 u51 51) u115 115),Z1053,Z1053⟩,⟨Z1951,Z6383,Z1951,Z1951⟩,⟨(R u57 Z2943 57),Z7350,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z440,Z4934,Z440,Z440⟩,⟨Z1224,(R Z5443 u100 100),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7581,Z3382,Z3382⟩⟩,⟨⟨(R u94 Z681 94),Z5057,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1471 u30 30),Z5571,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2431,Z6918,Z2431,Z2431⟩,⟨Z3649,Z7809,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z914,(R (R Z5203 u51 51) u115 115),Z914,Z914⟩,⟨(R u43 Z1767 43),Z5824,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u62 Z2789 62),Z7191,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4514,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1083,(R Z5352 u100 100),Z1083,Z1083⟩,⟨(R u7 Z1993 7),Z6603,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7412,Z3018,Z3018⟩⟩,⟨⟨(R u43 Z512 43),Z4960,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u121 Z1270 121),Z5466,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6830,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3451,Z7614,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),Z5078,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5665 u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6962,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3679⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,⟨(R Z968 u115 115),(R Z5247 u100 100),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1836,(R (R Z5854 u51 51) u115 115),Z1836,Z1836⟩,⟨Z2859,Z7239,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4675 u51 51) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1119 94),Z5376,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2036,Z6720,Z2036,Z2036⟩,⟨Z3211,Z7460,Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4999 u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R u76 Z2281 76),Z6859,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3506,Z7701,Z3506,Z3506⟩⟩,⟨⟨Z773,Z5105,Z773,Z773⟩,⟨Z1595,(R Z5692 u100 100),Z1595,Z1595⟩,⟨(R u121 Z2538 121),Z7028,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z5150,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R (R Z5738 u51 51) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7077,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨Z247,(R (R Z4294 u51 51) u115 115),Z247,Z247⟩,⟨(R u116 Z1009 116),(R (R Z5287 u51 51) u115 115),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1922,Z6213,Z1922,Z1922⟩,⟨(R u116 Z2910 116),Z7294,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4915,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R (R Z5409 u51 51) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),Z6775,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3335,Z7538,Z3335,Z3335⟩⟩,⟨⟨Z651,Z5039,Z651,Z651⟩,⟨(R Z1391 u92 92),Z5545,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u43 Z2402 43),Z6890,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3594,Z7783,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨Z899,Z5180,Z899,Z899⟩,⟨Z1746,Z5776,Z1746,Z1746⟩,⟨(R (R Z2766 u118 118) u125 125),Z7148,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4472 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1062,Z5316,Z1062,Z1062⟩,⟨(R (R Z1971 u110 110) u118 118),Z6457,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),Z7372,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4944,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1231,(R Z5448 u100 100),Z1231,Z1231⟩,⟨Z2145,Z6806,Z2145,Z2145⟩,⟨Z3388,Z7585,Z3388,Z3388⟩⟩,⟨⟨(R u94 Z692 94),Z5062,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1476 94),Z5576,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2443,Z6924,Z2443,Z2443⟩,⟨Z3656,Z7819,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,Z5208,Z938,Z938⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z5834,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z2827,Z7197,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4570 u51 51) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1100 u30 30),(R Z5357 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2007 71),Z6637,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7418,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R Z545 u107 107),Z4965,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1277 121),Z5470,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2200 43),Z6834,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3456,Z7627,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),Z5084,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 Z1555 32),(R Z5669 u100 100),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6984,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4144 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u28 Z972 28),(R Z5252 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1879,Z5861,Z1879,Z1879⟩,⟨(R Z2872 u115 115),Z7245,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4698 u51 51) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5381,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6732,Z2044,Z2044⟩,⟨(R Z3234 u64 64),Z7480,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R (R Z5007 u51 51) u115 115),Z599,Z599⟩,⟨(R u28 Z1347 28),Z5503,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z6864,Z2310,Z2310⟩,⟨Z3524,Z7707,Z3524,Z3524⟩⟩,⟨⟨Z788,Z5114,Z788,Z788⟩,⟨(R Z1601 u96 96),(R Z5697 u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2551 121),Z7044,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z5154,Z859,Z859⟩,⟨(R u65 Z1703 65),(R (R Z5743 u51 51) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2729,Z7092,Z2729,Z2729⟩⟩,⟨⟨Z269,(R Z4322 u100 100),Z269,Z269⟩,⟨Z1023,Z5294,Z1023,Z1023⟩,⟨Z1928,Z6301,Z1928,Z1928⟩,⟨(R (R Z2928 u118 118) u128 128),Z7299,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4920,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z5416,Z1182,Z1182⟩,⟨(R Z2082 u100 100),Z6784,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3355,Z7557,Z3355,Z3355⟩⟩,⟨⟨Z657,Z5044,Z657,Z657⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5550,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u43 Z2408 43),Z6895,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3613,Z7791,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,(R (R Z5186 u51 51) u115 115),Z905,Z905⟩,⟨Z1758,(R (R Z5782 u51 51) u115 115),Z1758,Z1758⟩,⟨(R Z2771 u125 125),Z7166,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4489 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,Z5323,Z1072,Z1072⟩,⟨(R (R Z1976 u110 110) u118 118),Z6513,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7383,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4948,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z6811,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3422,Z7600,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5068 u51 51) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1485,Z5583,Z1485,Z1485⟩,⟨Z2451,Z6933,Z2451,Z2451⟩,⟨Z3666,Z7824,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3955 u51 51) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u51 51),(R (R Z5217 u51 51) u115 115),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1820,Z5840,Z1820,Z1820⟩,⟨Z2839,Z7206,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),Z4628,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1104 94),(R Z5362 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2016 71),Z6677,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7439,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z4978,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1290 28),Z5488,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u43 Z2211 43),Z6848,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3489,Z7659,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),Z5092,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 Z1562 32),(R (R (R Z5682 u51 51) u100 100) u115 115),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2498,Z7005,Z2498,Z2498⟩,Z3713⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4171 u51 51) u115 115),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z978 28),(R Z5257 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1897,Z5975,Z1897,Z1897⟩,⟨(R Z2876 u115 115),Z7265,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4707 u51 51) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5393,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2050,Z6751,Z2050,Z2050⟩,⟨Z3256,Z7494,Z3256,Z3256⟩⟩,⟨⟨Z620,Z5014,Z620,Z620⟩,⟨Z1358,(R Z5522 u100 100),Z1358,Z1358⟩,⟨(R Z2319 u46 46),Z6870,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3534,Z7715,Z3534,Z3534⟩⟩,⟨⟨Z799,(R Z5131 u100 100),Z799,Z799⟩,⟨Z1605,(R Z5702 u100 100),Z1605,Z1605⟩,⟨(R Z2581 u52 52),Z7056,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5137 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5712 u51 51) u115 115),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u116 Z2589 116),Z7068,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4234 u51 51) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z997,Z5265,Z997,Z997⟩,⟨Z1903,Z6031,Z1903,Z1903⟩,⟨Z2888,Z7274,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z368 71),Z4906,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5400,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,Z6759,Z2059,Z2059⟩,⟨(R (R Z3261 u125 125) u128 128),Z7515,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z635,Z5029,Z635,Z635⟩,⟨Z1384,(R Z5531 u100 100),Z1384,Z1384⟩,⟨Z2339,Z6880,Z2339,Z2339⟩,⟨Z3569,Z7771,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z5172,Z882,Z882⟩,⟨Z1723,Z5761,Z1723,Z1723⟩,⟨Z2741,Z7123,Z2741,Z2741⟩⟩,⟨⟨Z292,Z4368,Z292,Z292⟩,⟨Z1046,Z5302,Z1046,Z1046⟩,⟨(R Z1948 u46 46),Z6359,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2940 57),Z7339,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1200 32),(R (R Z5426 u51 51) u115 115),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2115 121),Z6794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z7573,Z3375,Z3375⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5051,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1464,Z5566,Z1464,Z1464⟩,⟨Z2425,Z6908,Z2425,Z2425⟩,⟨Z3642,Z7800,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z911,Z5198,Z911,Z911⟩,⟨Z1763,(R (R Z5818 u51 51) u115 115),Z1763,Z1763⟩,⟨(R u62 Z2783 62),Z7183,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4500 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5334,Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z6585,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7398,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z486,Z4955,Z486,Z486⟩,⟨(R u57 Z1254 57),Z5461,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6817,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3445,Z7607,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z5074,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5660 u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2461,Z6939,Z2461,Z2461⟩,⟨Z3674,Z7837,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4100,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z5225,Z964,Z964⟩,⟨Z1829,Z5847,Z1829,Z1829⟩,⟨Z2853,Z7223,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4655 u51 51) u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1113 94),Z5370,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2023 71),Z6716,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),Z7456,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4996 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1322,(R (R Z5494 u51 51) u115 115),Z1322,Z1322⟩,⟨(R u43 Z2247 43),Z6855,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3501,Z7697,Z3501,Z3501⟩⟩,⟨⟨Z762,Z5099,Z762,Z762⟩,⟨Z1591,(R (R (R Z5688 u51 51) u100 100) u115 115),Z1591,Z1591⟩,⟨(R (R Z2506 u110 110) u128 128),Z7017,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5144,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5732,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 (R u116 Z2703 116) 124),Z7073,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4265 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 Z1003 116),Z5273,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1919,Z6139,Z1919,Z1919⟩,⟨(R Z2902 u64 64),Z7284,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z387,Z4911,Z387,Z387⟩,⟨(R u71 Z1167 71),Z5405,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,Z6768,Z2072,Z2072⟩,⟨Z3322,Z7531,Z3322,Z3322⟩⟩,⟨⟨Z647,Z5036,Z647,Z647⟩,⟨(R Z1388 u92 92),Z5539,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6887,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3586,Z7778,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z5177,Z892,Z892⟩,⟨Z1732,Z5770,Z1732,Z1732⟩,⟨Z2757,Z7144,Z2757,Z2757⟩⟩,⟨⟨Z296,Z4408,Z296,Z296⟩,⟨Z1056,Z5307,Z1056,Z1056⟩,⟨Z1954,Z6413,Z1954,Z1954⟩,⟨(R u57 Z2944 57),Z7362,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z458,(R Z4940 u100 100),Z458,Z458⟩,⟨Z1227,(R Z5444 u100 100),Z1227,Z1227⟩,⟨(R u121 Z2128 121),Z6801,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7582,Z3384,Z3384⟩⟩,⟨⟨(R u94 Z686 94),Z5058,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1472 u30 30),(R (R Z5572 u51 51) u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2435,Z6919,Z2435,Z2435⟩,⟨Z3651,Z7812,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z5204,Z915,Z915⟩,⟨(R Z1788 u51 51),Z5827,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u62 Z2790 62),Z7193,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4530,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,(R Z5353 u100 100),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6609,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7414,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4961 u51 51) u115 115),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),Z5467,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2194 43),Z6831,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3452,Z7615,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),Z5081,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5666 u100 100),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6967,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3689⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4130,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z969 u115 115),(R Z5248 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1839 u52 52),(R (R Z5856 u51 51) u115 115),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2860,Z7240,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4676 u51 51) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),(R (R Z5377 u51 51) u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2038,Z6724,Z2038,Z2038⟩,⟨Z3231,Z7461,Z3231,Z3231⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5001 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1343 28),(R (R Z5499 u51 51) u115 115),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6860,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3517,Z7702,Z3517,Z3517⟩⟩,⟨⟨(R u32 Z774 32),Z5108,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1597,(R (R (R Z5693 u51 51) u100 100) u115 115),Z1597,Z1597⟩,⟨(R u121 Z2541 121),Z7031,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z5151,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5739,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R (R Z2715 u100 100) u115 115) 116),Z7087,(R u116 (R (R Z2715 u100 100) u115 115) 116),(R u116 (R (R Z2715 u100 100) u115 115) 116)⟩⟩,⟨⟨Z262,(R (R Z4295 u51 51) u115 115),Z262,Z262⟩,⟨(R u116 Z1012 116),Z5288,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1923,Z6247,Z1923,Z1923⟩,⟨(R u116 Z2911 116),Z7295,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4916 u51 51) u115 115),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1174 71),(R (R Z5411 u51 51) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),Z6779,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3351,Z7542,Z3351,Z3351⟩⟩,⟨⟨Z652,Z5041,Z652,Z652⟩,⟨(R Z1392 u92 92),(R (R Z5546 u51 51) u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2404,Z6892,Z2404,Z2404⟩,⟨Z3595,Z7787,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,Z5182,Z901,Z901⟩,⟨Z1755,Z5778,Z1755,Z1755⟩,⟨(R (R Z2767 u118 118) u125 125),Z7153,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4484 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1064,Z5317,Z1064,Z1064⟩,⟨(R Z1973 u118 118),Z6463,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2948 57),Z7378,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4945,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1232 u96 96),(R (R (R Z5449 u51 51) u100 100) u115 115),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2151,Z6807,Z2151,Z2151⟩,⟨Z3390,Z7587,Z3390,Z3390⟩⟩,⟨⟨(R Z700 u110 110),Z5063,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u94 Z1478 94),(R (R Z5578 u51 51) u115 115),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2448 u107 107),Z6925,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3661,Z7820,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u51 51),(R Z5210 u100 100),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z5836,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2829,Z7199,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4571 u51 51) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5358 u51 51) u100 100) u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2010 71),Z6639,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7435,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u76 Z573 76),Z4969,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1279 121),Z5472,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2206 43),Z6835,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3458,Z7639,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),Z5087,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 Z1556 32),(R Z5671 u100 100),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2485,Z6988,Z2485,Z2485⟩,Z3708⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4164,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z973,(R (R (R Z5253 u51 51) u100 100) u115 115),Z973,Z973⟩,⟨Z1893,(R (R Z5863 u51 51) u115 115),Z1893,Z1893⟩,⟨(R Z2873 u115 115),Z7258,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4699 u51 51) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5390,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z6733,Z2047,Z2047⟩,⟨(R Z3235 u64 64),Z7487,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z609,Z5008,Z609,Z609⟩,⟨(R u28 Z1349 28),Z5505,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,Z6865,Z2313,Z2313⟩,⟨Z3525,Z7708,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z791 76),(R Z5127 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1602 u96 96),(R (R (R Z5698 u51 51) u100 100) u115 115),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2556 u115 115),Z7048,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5156,Z864,Z864⟩,⟨(R u65 Z1704 65),(R (R Z5744 u51 51) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2732,Z7098,Z2732,Z2732⟩⟩,⟨⟨Z270,(R (R Z4350 u51 51) u115 115),Z270,Z270⟩,⟨Z1025,Z5295,Z1025,Z1025⟩,⟨Z1931,Z6305,Z1931,Z1931⟩,⟨(R u57 Z2936 57),Z7300,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4921,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1184 32),(R Z5419 u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2083,Z6785,Z2083,Z2083⟩,⟨Z3357,Z7561,Z3357,Z3357⟩⟩,⟨⟨Z663,Z5046,Z663,Z663⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5560,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u43 Z2413 43),Z6896,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3615,Z7793,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z5189,Z906,Z906⟩,⟨(R Z1759 u100 100),Z5783,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u62 Z2774 62),Z7167,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4490 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1073,Z5326,Z1073,Z1073⟩,⟨Z1977,Z6515,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z7384,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4949,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1239 57),Z5457,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2162 u46 46),Z6812,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3425,Z7601,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),Z5069,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,(R Z5653 u100 100),Z1487,Z1487⟩,⟨(R Z2452 u107 107),Z6934,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3668,Z7826,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z944,Z5218,Z944,Z944⟩,⟨Z1822,Z5842,Z1822,Z1822⟩,⟨(R Z2848 u51 51),Z7216,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4631 u51 51) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,Z5363,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6685,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7440,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4991 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1302 28),(R (R Z5489 u51 51) u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u43 Z2212 43),Z6849,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3491,Z7662,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),Z5095,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1566,(R Z5683 u100 100),Z1566,Z1566⟩,⟨(R (R Z2501 u110 110) u128 128),Z7008,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3715⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4172 u51 51) u115 115),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z981 28),Z5258,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1898,Z5987,Z1898,Z1898⟩,⟨(R Z2877 u115 115),Z7267,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u71 Z364 71),Z4712,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z5396,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z6753,Z2052,Z2052⟩,⟨Z3257,Z7496,Z3257,Z3257⟩⟩,⟨⟨Z621,Z5015,Z621,Z621⟩,⟨Z1359,(R Z5524 u100 100),Z1359,Z1359⟩,⟨(R Z2320 u46 46),Z6874,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3546,Z7723,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z802 76),(R Z5132 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5704 u100 100),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2582 u52 52),Z7059,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5138,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2590 116),Z7069,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4235 u51 51) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z999,Z5270,Z999,Z999⟩,⟨Z1905,Z6053,Z1905,Z1905⟩,⟨Z2894,Z7275,Z2894,Z2894⟩⟩,⟨⟨(R u71 Z369 71),Z4907,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5402,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,Z6760,Z2064,Z2064⟩,⟨(R Z3263 u125 125),Z7517,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z641,Z5030,Z641,Z641⟩,⟨Z1385,Z5532,Z1385,Z1385⟩,⟨(R (R Z2342 u110 110) u125 125),Z6884,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3570,Z7772,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R (R Z5173 u51 51) u115 115),Z885,Z885⟩,⟨Z1724,(R (R Z5763 u51 51) u115 115),Z1724,Z1724⟩,⟨Z2743,Z7124,Z2743,Z2743⟩⟩,⟨⟨Z293,(R Z4376 u100 100),Z293,Z293⟩,⟨Z1048,(R (R Z5303 u51 51) u115 115),Z1048,Z1048⟩,⟨(R Z1949 u46 46),Z6371,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2941 57),Z7345,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4932 u51 51) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1205,Z5427,Z1205,Z1205⟩,⟨(R u121 Z2117 121),Z6795,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z7579,Z3376,Z3376⟩⟩,⟨⟨Z679,Z5053,Z679,Z679⟩,⟨(R Z1469 u30 30),Z5568,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2429,Z6910,Z2429,Z2429⟩,⟨Z3644,Z7802,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z912,Z5201,Z912,Z912⟩,⟨(R Z1764 u100 100),Z5820,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u62 Z2786 62),Z7184,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4501 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R (R Z5335 u51 51) u115 115),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6589,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7400,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z491,Z4956,Z491,Z491⟩,⟨(R u121 Z1265 121),Z5463,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6818,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3446,Z7609,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z5076 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5662 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2463,Z6941,Z2463,Z2463⟩,⟨Z3675,Z7843,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4103 u51 51) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u115 115),Z5231,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1831,Z5851,Z1831,Z1831⟩,⟨Z2854,Z7224,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4656 u51 51) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,Z5374,Z1114,Z1114⟩,⟨Z2024,Z6717,Z2024,Z2024⟩,⟨(R u62 Z3188 62),Z7457,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4997 u51 51) u100 100) u115 115),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u94 Z1331 94),Z5495,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2253,Z6856,Z2253,Z2253⟩,⟨Z3503,Z7698,Z3503,Z3503⟩⟩,⟨⟨(R u32 Z768 32),Z5101,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1592,(R Z5689 u100 100),Z1592,Z1592⟩,⟨Z2507,Z7018,Z2507,Z2507⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5145,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R (R Z5733 u51 51) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2705 116),Z7074,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4266 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 Z1006 116),Z5274,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1920,Z6197,Z1920,Z1920⟩,⟨(R (R Z2903 u52 52) u64 64),Z7287,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4913,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5407,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z6772,Z2076,Z2076⟩,⟨Z3323,Z7535,Z3323,Z3323⟩⟩,⟨⟨Z649,(R (R Z5037 u51 51) u115 115),Z649,Z649⟩,⟨(R Z1389 u92 92),Z5541,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2347 u125 125),Z6888,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3589,Z7779,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3831,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,(R (R Z5178 u51 51) u115 115),Z894,Z894⟩,⟨Z1743,(R (R Z5774 u51 51) u115 115),Z1743,Z1743⟩,⟨Z2758,Z7145,Z2758,Z2758⟩⟩,⟨⟨Z297,Z4410,Z297,Z297⟩,⟨Z1058,Z5309,Z1058,Z1058⟩,⟨Z1957,Z6415,Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z7366,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨(R Z1229 u96 96),(R Z5446 u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2131 u107 107),Z6802,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3385,Z7583,Z3385,Z3385⟩⟩,⟨⟨Z689,Z5059,Z689,Z689⟩,⟨(R u94 Z1474 94),Z5573,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2437,Z6920,Z2437,Z2437⟩,⟨Z3653,Z7814,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z916,Z5205,Z916,Z916⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5829 u51 51) u115 115),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 Z2792 62),Z7194,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4535 u51 51) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1089,(R Z5355 u100 100),Z1089,Z1089⟩,⟨(R u7 Z1996 7),Z6611,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z7415,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4962,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1274 121),(R (R Z5468 u51 51) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u43 Z2196 43),Z6832,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3454,Z7623,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),Z5082,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,(R (R (R Z5667 u51 51) u100 100) u115 115),Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z6976,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4136,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z970,(R Z5250 u100 100),Z970,Z970⟩,⟨(R Z1844 u52 52),Z5857,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2865,Z7241,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z341 7),Z4690,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z5378,Z1129,Z1129⟩,⟨Z2041,Z6726,Z2041,Z2041⟩,⟨(R Z3232 u64 64),Z7463,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5005,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1344 28),(R (R Z5500 u51 51) u115 115),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6862,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3519,Z7704,Z3519,Z3519⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5110 u51 51) u115 115),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1598,(R Z5694 u100 100),Z1598,Z1598⟩,⟨(R u121 Z2542 121),Z7033,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5152 u51 51) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5740,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,Z7088,Z2719,Z2719⟩⟩,⟨⟨Z267,Z4310,Z267,Z267⟩,⟨(R u116 Z1015 116),Z5292,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1924,Z6263,Z1924,Z1924⟩,⟨Z2914,Z7296,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z415 65),Z4917,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z5412,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2080,Z6780,Z2080,Z2080⟩,⟨Z3352,Z7547,Z3352,Z3352⟩⟩,⟨⟨Z653,(R (R Z5042 u51 51) u115 115),Z653,Z653⟩,⟨Z1393,Z5547,Z1393,Z1393⟩,⟨(R u43 Z2406 43),Z6893,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3596,Z7788,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z902,(R (R Z5183 u51 51) u115 115),Z902,Z902⟩,⟨Z1756,(R (R Z5779 u51 51) u115 115),Z1756,Z1756⟩,⟨(R (R Z2769 u118 118) u125 125),Z7154,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4485 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,Z5321,Z1067,Z1067⟩,⟨(R (R Z1974 u110 110) u118 118),Z6503,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7379,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨(R Z1233 u96 96),(R Z5451 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2157 u46 46),Z6809,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3413,Z7597,Z3413,Z3413⟩⟩,⟨⟨Z705,Z5066,Z705,Z705⟩,⟨(R u94 Z1479 94),(R (R Z5580 u51 51) u115 115),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2449 u107 107),Z6927,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3663,Z7822,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z941 u51 51),Z5211,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z5838 u51 51) u115 115),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2833,Z7202,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4572 u51 51) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1102 u30 30),(R Z5359 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2012 71),Z6653,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3057 121),Z7436,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4973,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1280 121),(R (R Z5483 u51 51) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2207 43),Z6836,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3470,Z7642,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),Z5088,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 Z1557 32),(R Z5680 u100 100),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2487,Z7001,Z2487,Z2487⟩,Z3710⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4168,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u28 Z975 28),(R Z5254 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1894,(R (R Z5865 u51 51) u115 115),Z1894,Z1894⟩,⟨(R Z2874 u115 115),Z7261,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4700 u51 51) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5391,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,Z6749,Z2048,Z2048⟩,⟨Z3254,Z7490,Z3254,Z3254⟩⟩,⟨⟨Z615,Z5009,Z615,Z615⟩,⟨(R u28 Z1351 28),Z5507,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2316 u46 46),Z6866,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3530,Z7713,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z795 76),(R Z5128 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1603 u96 96),(R (R (R Z5699 u51 51) u100 100) u115 115),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,Z7054,Z2560,Z2560⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z5165,Z875,Z875⟩,⟨Z1706,Z5747,Z1706,Z1706⟩,⟨Z2735,Z7107,Z2735,Z2735⟩⟩,⟨⟨Z285,(R (R Z4351 u51 51) u115 115),Z285,Z285⟩,⟨Z1028,(R (R Z5298 u51 51) u115 115),Z1028,Z1028⟩,⟨Z1937,Z6307,Z1937,Z1937⟩,⟨(R u57 Z2937 57),Z7302,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4925 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1193 32),Z5421,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6786,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3359,Z7563,Z3359,Z3359⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5047 u51 51) u115 115),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z5562,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨(R u43 Z2414 43),Z6897,(R u43 Z2414 43),(R u43 Z2414 43)⟩,⟨Z3617,Z7795,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z5193,Z908,Z908⟩,⟨(R Z1760 u100 100),Z5785,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 Z2777 62),Z7173,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4492 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1074,(R Z5328 u100 100),Z1074,Z1074⟩,⟨(R u7 Z1981 7),Z6529,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7389,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4951,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),Z5458,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z6813,Z2164,Z2164⟩,⟨Z3427,Z7602,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z5070,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),(R Z5657 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2453 u107 107),Z6935,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3670,Z7827,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z5219,Z945,Z945⟩,⟨Z1823,(R (R Z5843 u51 51) u115 115),Z1823,Z1823⟩,⟨Z2849,Z7218,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z333 71),Z4650,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 Z1107 94),Z5367,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2019 71),Z6705,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7441,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4992 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1313 u30 30),Z5490,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2242,Z6851,Z2242,Z2242⟩,⟨Z3495,Z7668,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z751 71),Z5096,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1569,(R Z5684 u100 100),Z1569,Z1569⟩,⟨(R (R Z2503 u110 110) u128 128),Z7011,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3716⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4176,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z982,Z5262,Z982,Z982⟩,⟨Z1899,Z5993,Z1899,Z1899⟩,⟨Z2878,Z7268,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),Z4720,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5397,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z6755,Z2053,Z2053⟩,⟨(R (R Z3258 u125 125) u128 128),Z7497,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z625,(R (R Z5016 u51 51) u115 115),Z625,Z625⟩,⟨Z1378,(R Z5525 u100 100),Z1378,Z1378⟩,⟨Z2332,Z6875,Z2332,Z2332⟩,⟨Z3550,Z7727,Z3550,Z3550⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5133 u51 51) u100 100) u115 115),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5706 u100 100),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2584 u52 52),Z7060,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32133 ok32133)
